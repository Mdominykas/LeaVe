from __future__ import annotations
from __future__ import absolute_import
from __future__ import print_function
from pathlib import Path
import re
import uuid
from typeguard import typechecked
import yaml
import json
import difflib
from optparse import OptionParser
from lark import Lark, tree, Token, Visitor
import math
from datetime import datetime 
from typing import List

from config import CONF
from counterexample_checking import VCDAnalyzer
from observations import InitialStateConstraintList, Observation, ObservationList, ObservationPrediction, PreparedObservation, PreparedObservationAtom, PreparedObservationList, initObservations, init_initial_state_vars
from verification_environment import VerificationEnvironment
from yosys_cmd_manager import YosysCommandManager
from util import *

# Note the spaces needed for Verilog escaped names
class VBuild:
    def __init__(self):
        pass

    @staticmethod
    @typechecked
    def assert_property(wire_name: str) -> str:
        return f"\t assert property ( {wire_name} );"

    @staticmethod
    @typechecked
    def assume_property(wire_name: str) -> str:
        return f"\t assume property ( {wire_name} );"

    @staticmethod
    @typechecked
    def declare_wire(wire_name: str, expr: str, width: int=1) -> str:
        width_part = "" if width == 1 else "[{}:0] ".format(width - 1)
        return "wire {}{} = {} ;".format(width_part, wire_name, expr)
    
    @staticmethod
    @typechecked
    def assignment(wire_name: str, expr: str) -> str:
        return "assign {} = {} ;".format(wire_name, expr)
    
    @staticmethod
    @typechecked
    def build_and(wires: List[str]) -> str:
        if len(wires) == 0:
            return "(1)"
        if len(wires) == 1:
            return "( {} )".format(wires[0])
        mid = len(wires) // 2
        return "( {} && {} )".format(VBuild.build_and(wires[:mid]), VBuild.build_and(wires[mid:]))
    
    @staticmethod
    @typechecked
    def build_impl(wire_a: str, wire_b: str) -> str:
        return f"(! ( {wire_a} ) || ( {wire_b} ) )"

    @staticmethod
    @typechecked
    def build_or(wires: List[str]) -> str:
        assert len(wires) > 0, "wires should not be empty"
        return " || ".join(["( {} )".format(wire) for wire in wires])
    
    @staticmethod
    @typechecked
    def build_not(wire: str) -> str:
        return "(! {} )".format(wire)
    
    # init means initial state for bmc
    @staticmethod
    @typechecked
    def on_init(expr: str) -> str:
        return f"( (CYCLE_NUM != 0) || ( {expr} ) )"
    
    # startup means initial state of the processor
    @staticmethod
    @typechecked
    def on_startup(expr: str) -> str:
        return f"( ({CONF.initRegister} != 1) || ( {expr} ) )"
    
    @staticmethod
    @typechecked
    def on_cycle(cycle_num: int, expr: str) -> str:
        return "( (CYCLE_NUM != {}) || ( {} ) )".format(cycle_num, expr)
    

    @staticmethod
    @typechecked
    def retire_wire() -> str:
        return "Retire_obs_trg_arg0"

    @staticmethod
    @typechecked
    def on_both_sides_retire(expr: str) -> str:
        return "(( ! ( {} && {} ) ) || ( {} ))".format(VBuild.left(VBuild.retire_wire()), VBuild.right(VBuild.retire_wire()), expr)

    @staticmethod
    @typechecked
    def left_eq_right(wire_name: str) -> str:
        l = "left.{}".format(wire_name)
        r = "right.{}".format(wire_name)
        return "{} {} {} ".format( l, CONF.selfCompositionEquality, r)

    @staticmethod
    @typechecked
    def left(wire_name: str) -> str:
        return "left.{}".format(wire_name)
    
    @staticmethod
    @typechecked
    def right(wire_name: str) -> str:
        return "right.{}".format(wire_name)


class VerilogConstructor:
    def __init__(self):
        self.exprs = []

    @typechecked
    def add(self, expr: str):
        self.exprs.append(expr)

    @typechecked
    def to_string(self) -> str:
        return "\n".join(self.exprs)
    
    def add_comment(self, comment: str):
        assert "\n" not in comment, "Single line comments should not contain new lines"
        self.exprs.append("// " + comment)
    

####
#### Helper functions for product circuit
####


@typechecked
def equiv_prediction(constr: VerilogConstructor, obs_pred: ObservationPrediction, postfix: str):
    wire_name = "{}_{}".format(obs_pred.id, postfix)

    appl_eq = VBuild.left_eq_right(obs_pred.applicability)
    attr_eq = VBuild.left_eq_right(obs_pred.observation.var)

    appl_r = VBuild.right(obs_pred.applicability)

    same_obs = "({} && ((! {} ) || ({} )))".format(appl_eq, appl_r, attr_eq)

    lft_avail = VBuild.left(obs_pred.avail)
    rgt_avail = VBuild.right(obs_pred.avail)

    expr = VBuild.build_or([VBuild.build_not(lft_avail), VBuild.build_not(rgt_avail), same_obs])

    constr.add(VBuild.declare_wire(wire_name, expr))

@typechecked
def selfCompositionObservationPredictionEquivalence(constr: VerilogConstructor, wireId: str, obs_predictions: List[ObservationPrediction], prefix: str) -> None:
    assert wireId == "src_equiv"

    for obs_pred in obs_predictions:
        # TODO: this looks extremely sus. I should refactor all those random names into separate classes
        # Like class LeftWireName, etc.
        equiv_prediction(constr, obs_pred, postfix=prefix)

    equiv_cond = VBuild.build_and(["{}_{}".format(obs_pred.id, prefix) for obs_pred in obs_predictions] )
    constr.add(VBuild.declare_wire(wireId, equiv_cond))
    

@typechecked
def selfCompositionObservationEquivalence(constr: VerilogConstructor, wireId: str, obs_list: PreparedObservationList, prefix: str) -> None:
    wire_names = [self_composition_equiv_constraint(constr, obs, prefix) for obs in obs_list.get_observation_list()]
    equiv_cond = VBuild.build_and(wire_names)
    if wireId == "src_equiv":
        equiv_cond = VBuild.on_both_sides_retire(equiv_cond)
    constr.add(VBuild.declare_wire(wireId, equiv_cond))

@typechecked
def selfCompositionStateInvariant(wire_id: str, inv_vars: PreparedObservationList, prefix: str, constr: VerilogConstructor):
    wires = []
    for obs in inv_vars.get_observation_list():
        wire_name = "{}_{}".format(obs.id, prefix)

        left_attrs = []
        for arg in obs.attrs:
            wire = VBuild.left(arg.var)
            if arg.init:
                wire = VBuild.on_startup(wire)
            left_attrs.append(wire)
        left_cond = VBuild.left(obs.cond.var)
        left = VBuild.build_impl(left_cond, VBuild.build_and(left_attrs))

        right_attrs = []
        for arg in obs.attrs:
            wire = VBuild.right(arg.var)
            if arg.init:
                wire = VBuild.on_startup(wire)
            right_attrs.append(wire)
        right_cond = VBuild.right(obs.cond.var)
        right = VBuild.build_impl(right_cond, VBuild.build_and(right_attrs))

        res = VBuild.build_and([right, left])
        if obs.init:
            res = VBuild.on_startup(res)
       
        wires.append(wire_name)
        constr.add(VBuild.declare_wire(wire_name, res))
        if CONF.minimize_failing_assumptions:
            constr.add(VBuild.assume_property(wire_name))

    constr.add(VBuild.declare_wire(wire_id, VBuild.build_and(wires)))

# TODO: this could be merged with state assumptions
@typechecked
def declare_inductive_state_invariant_wire(constr: VerilogConstructor, obs: PreparedObservation, cstrType: str):
    wire_name = "{}_{}".format(obs.id, cstrType)
    # TODO: I am discarding init, cause it's inductive invariant
    left_comb = [VBuild.left(arg.var) for arg in obs.attrs]
    left_cond = VBuild.left(obs.cond.var)
    left_wire = VBuild.build_impl(left_cond, VBuild.build_and(left_comb))

    right_comb = [VBuild.right(arg.var) for arg in obs.attrs]
    right_cond = VBuild.right(obs.cond.var)
    right_wire = VBuild.build_impl(right_cond, VBuild.build_and(right_comb))
    
    constr.add(VBuild.declare_wire(wire_name, VBuild.build_and([left_wire, right_wire])))

@typechecked
def self_composition_inductive_state_invariant(wire_id: str, inductive_inv_vars: PreparedObservationList, prefix: str, constr: VerilogConstructor):
    for obs in inductive_inv_vars.get_observation_list():
        declare_inductive_state_invariant_wire(constr, obs, prefix)
    wires = ["{}_{}".format(obs.id, prefix) for obs in inductive_inv_vars.get_observation_list()]
    constr.add(VBuild.declare_wire(wire_id, VBuild.build_and(wires)))

def sv_literal(value, width):
    assert 0 <= value < (1 << width), (value, width)
    return "{}'b{:0{}b}".format(width, value, width)

@typechecked
def satisfaction_of_initial_state_constraints(wire_id: str, constraints: InitialStateConstraintList) -> str:
    constr_str_list = []
    wire_assumptions = []
    for c in constraints.get_constraints():
        right = VBuild.right(c.var)
        left = VBuild.left(c.var)
        left_eq_right = "{} {} {}".format(left, CONF.selfCompositionEquality, right)
        constr_str_list.append(left_eq_right)

        if c.val is not None:
            left_eq_val = "{} {} {}".format(left, CONF.selfCompositionEquality, sv_literal(c.val, c.width))
            constr_str_list.append(left_eq_val)

        per_constraint = [left_eq_right] + ([left_eq_val] if c.val is not None else [])
        wire_assumptions.append(
            VBuild.assume_property(VBuild.on_startup(VBuild.build_and(per_constraint))))

    large_conjunction = VBuild.declare_wire(wire_id, VBuild.build_and(constr_str_list))

    if CONF.minimize_failing_assumptions:
        return '\n'.join(wire_assumptions) + '\n' + large_conjunction
    return large_conjunction

@typechecked
def self_composition_equiv_constraint(constr: VerilogConstructor, observation: PreparedObservation, cstrType: str) -> str:
    wire_name = rename_dot("{}_{}".format(observation.id, cstrType))
    cond_eq = VBuild.left_eq_right(observation.cond.var)

    expr = cond_eq
    if len(observation.attrs) > 0:
        # We only check cond of right, because both are equal
        cond_r = VBuild.right(observation.cond.var)
        attr_eq = VBuild.build_and([VBuild.left_eq_right(a.var) for a in observation.attrs])
        expr = "{} && (! {} || ( {} ) )".format(expr, cond_r, attr_eq)

    constr.add(VBuild.declare_wire(wire_name, expr))

    return wire_name

def selfCompositionCycleDelayedCheck(src_obs_list: PreparedObservationList, trg_obs_list: PreparedObservationList, initial_state_constraints: InitialStateConstraintList, state_assumption_vars: PreparedObservationList, inductive_state_invariants_vars: PreparedObservationList, case_name):
    clock = CONF.clockInput
    trg = trg_obs_list.get_combined_name()
    delayed_trg = "delayed_trg_equiv"
    delayed_trg_now = "delayed_trg_equiv_now"
    # Here I am adding a bit of slack with 5 and 1 to avoid off by one errors
    reg_size = math.floor( math.log2(int(CONF.lookAhead) + 5) ) + 1
    vc = VerilogConstructor()
    vc.add_comment("CYCLE_NUM goes through 0, 1, ... CONF.lookAhead over the entire execution")
    vc.add(f"\t reg  [{reg_size} : 0 ] CYCLE_NUM;")
    vc.add("\t " + VBuild.declare_wire("LAST_CYCLE", str(CONF.lookAhead), width=reg_size + 1))

    vc.add(f"\t always @ (posedge {clock}) begin")
    vc.add(f"\t\t if (CYCLE_NUM <= {CONF.lookAhead}) begin")
    vc.add(f"\t\t\t CYCLE_NUM <= CYCLE_NUM + 1;")
    vc.add(f"\t\t end")
    vc.add(f"\t end")

    if CONF.do_inductive_invariant_verification:
        if case_name == "base":
            vc.add(VBuild.assume_property("CYCLE_NUM == 0"))
        else:
            vc.add(VBuild.assume_property("CYCLE_NUM <= 1"))
    else:
        # TODO: this might need to change when I will try with lookahead = 0
        assert int(CONF.lookAhead) >= 1, "I think this part is wrong if lookahead is zero"
        vc.add(VBuild.assume_property("CYCLE_NUM <= {}".format(CONF.lookAhead)))


    if not CONF.minimize_failing_assumptions:
        vc.add(VBuild.assume_property(state_assumption_vars.get_combined_name()))
    # TODO: I can add k-induction here
    if CONF.do_inductive_invariant_verification:
        if case_name == "base":
            if not CONF.minimize_failing_assumptions:
                vc.add(VBuild.assume_property(VBuild.on_cycle(0, initial_state_constraints.get_combined_name())))
            vc.add(VBuild.assert_property(VBuild.on_cycle(0, inductive_state_invariants_vars.get_combined_name())))
        elif case_name == "inductive":
            vc.add(VBuild.assume_property(VBuild.on_cycle(0, inductive_state_invariants_vars.get_combined_name())))
            vc.add(VBuild.assert_property(VBuild.on_cycle(1, inductive_state_invariants_vars.get_combined_name())))
        else:
            assert False
    else:
        vc.add(f"\t reg {delayed_trg};")
        vc.add("\t " + VBuild.declare_wire(delayed_trg_now, VBuild.on_cycle(1, trg)))
        vc.add(f"\t reg delayed_base_equiv;")
        vc.add(f"\t always @ (posedge {clock}) begin")
        vc.add(f"\t\t {delayed_trg} = {delayed_trg} && ({VBuild.on_cycle(1, trg)});")
        vc.add(f"\t\t delayed_base_equiv <= delayed_base_equiv && {VBuild.on_init(trg)};")
        vc.add(f"\t end")

        vc.add(VBuild.assume_property(src_obs_list.get_combined_name()))

        if case_name == "base":
            if not CONF.minimize_failing_assumptions:
                vc.add(VBuild.assume_property(VBuild.on_cycle(0, initial_state_constraints.get_combined_name())))

            # This enforces that delayed_trg_equiv is 1 on init
            vc.add(VBuild.assume_property(VBuild.on_init("delayed_base_equiv")))

            vc.add(VBuild.assert_property(VBuild.on_cycle(int(CONF.lookAhead), "delayed_base_equiv")))
        elif case_name == "inductive":
            vc.add(VBuild.assume_property(VBuild.on_init(trg)))

            # This enforces that delayed_trg_equiv is 1 on init
            vc.add(VBuild.assume_property(VBuild.on_init(delayed_trg)))

            vc.add(VBuild.assert_property(VBuild.on_cycle(int(CONF.lookAhead), delayed_trg)))
            # This needs to be done if lookahead is 1, cause otherwise it doesn't look fully
            vc.add(VBuild.assert_property(VBuild.on_cycle(int(CONF.lookAhead), delayed_trg_now)))
        else:
            assert False, "cases are base or inductive"

        vc.add(VBuild.assume_property(inductive_state_invariants_vars.get_combined_name()))

    # useful for sanity checks and so on
    # vc.add("assert property ((CYCLE_NUM != LAST) || 1'b0);")

    return vc.to_string() + "\n"


class LeftRightInputs:
    def __init__(self):
        self.ids = []
        self.rights = []
        self.lefts = []

    @typechecked
    def add_input(self, id: str, left: str, right: str):
        assert id not in self.ids, "There should not be duplicate ids (I can't deal with them)"
        self.ids.append(id)
        self.lefts.append(left)
        self.rights.append(right)

    @typechecked
    def get_side(self, side) -> List[tuple[str, str]]:
        assert side == "left" or side == "right", "Side must be either left of right"
        if side == "left":
            return list(zip(self.ids, self.lefts))
        else:
            return list(zip(self.ids, self.rights))

@typechecked
def selfCompositionModuleInstantiation(moduleName: str, side: str, vars_map: LeftRightInputs):
    moduleInst = "\t{} {} (\n".format(moduleName, side) 
    varsList = []
    for (var, val) in vars_map.get_side(side):
        varsList += [ ".{} ( {} )".format(var, val)  ]
    moduleInst += ' , \n'.join(["\t\t\t{}".format(var) for var in varsList])
    moduleInst += "\n\t\t);\n"
    return moduleInst

@typechecked
def parseInputs(inputList) -> LeftRightInputs:
    l_r_inputs = LeftRightInputs()
    for i in inputList:
        id = i.get("id")
        left = i.get("valueLeft")
        right = i.get("valueRight")
        l_r_inputs.add_input(id, left, right)
    return l_r_inputs


@typechecked
def constructProductCircuit(common_env: VerificationEnvironment, base_ver_env: VerificationEnvironment, ind_ver_env: VerificationEnvironment, src_obs_list: PreparedObservationList, trg_obs_list: PreparedObservationList, initial_state_constraints: InitialStateConstraintList, state_assumption_vars: PreparedObservationList, inductive_state_invariants_vars: PreparedObservationList, clock, filtertype: str, use_predictor: bool):

    WIRE_DECLARATION_PLACEHOLDER = "//**Wire declarations**//"
    MODULE_DECLARATION_PLACEHOLDER = "//**Self-composed modules**//"
    INITIAL_STATE_PLACEHOLDER = "//**Initial state**//"
    STATE_INVARIANT_PLACEHOLDER = "//**State invariants**//"
    INIT_REGISTER_PLACEHOLDER = "//**Init register**//"
    STUTTERING_SIGNAL_PLACEHOLDER = "//**Stuttering Signal**//"
    VERIFICATION_CONDITIONS_PLACEHOLDER = "//**Verification conditions**//"
    INVARIANT_ASSERTIONS_PLACEHOLDER = "//**Invariant**//"

    # 0. Read product circuit template
    productCircuit_base = ""
    productCircuit_inductive = ""

    with open(common_env.target_path() / CONF.prodCircuitTemplate, 'r') as f:
        productCircuit_base = f.read()
        productCircuit_inductive = productCircuit_base


    # 1. Create wire declarations
    if WIRE_DECLARATION_PLACEHOLDER in productCircuit_base:
        wireDeclaration = ""
        wireDeclaration += "\t// wire declaration\n"
        wireDeclaration += "\n"
        productCircuit_base = productCircuit_base.replace(WIRE_DECLARATION_PLACEHOLDER, wireDeclaration)
        productCircuit_inductive = productCircuit_inductive.replace(WIRE_DECLARATION_PLACEHOLDER, wireDeclaration)
    else:
        print(f"The product circuit template at {CONF.prodCircuitTemplate} does not contain a placeholder {WIRE_DECLARATION_PLACEHOLDER}")
        exit(1)

    # 2. Init register
    if INIT_REGISTER_PLACEHOLDER in productCircuit_base:
        init = CONF.initRegister
        initDeclaration = ""
        initDeclaration += f"\t // auxiliary register for initial state\n"
        initRegisterBase = f"\t wire {init} = (CYCLE_NUM == 0);\n"
        initRegisterInductive = f"\t wire {init} = 0;\n"
        productCircuit_base = productCircuit_base.replace(INIT_REGISTER_PLACEHOLDER, initDeclaration + initRegisterBase)
        productCircuit_inductive = productCircuit_inductive.replace(INIT_REGISTER_PLACEHOLDER, initDeclaration + initRegisterInductive)
    else:
        assert False

    # 3.  stuttering signal
    if STUTTERING_SIGNAL_PLACEHOLDER in productCircuit_base:
        stutteringSignal = ""
        stutteringSignal += "\t// Stuttering signal\n"
        stutteringSignal += f"\twire stuttering_left ;\n"
        stutteringSignal += f"\twire stuttering_right ;\n"
        if CONF.do_inductive_invariant_verification:
            stutteringSignal += f"\tassign stuttering_left = 0 ;\n"
            stutteringSignal += f"\tassign stuttering_right = 0 ;\n"

        else:
            l_ret, r_ret = VBuild.left(VBuild.retire_wire()), VBuild.right(VBuild.retire_wire())
            stutteringSignal += f"\tassign stuttering_left = ( {l_ret} && ( ! {r_ret} ) ) ;\n"
            stutteringSignal += f"\tassign stuttering_right = ( {r_ret} && ( ! {l_ret} ) ) ;\n"
        # TODO: toliau nuo cia
        # verify() applies these per instance with the `stuttering` pass after read_slang.
        productCircuit_base = productCircuit_base.replace(STUTTERING_SIGNAL_PLACEHOLDER, stutteringSignal)
        productCircuit_inductive = productCircuit_inductive.replace(STUTTERING_SIGNAL_PLACEHOLDER, stutteringSignal)


    # 3. Instantiate modules
    if MODULE_DECLARATION_PLACEHOLDER in productCircuit_base:
        # 3.11 Read inputs
        l_r_inputs = parseInputs([i for i in CONF.inputs if i.get("id") != "stuttering_signal"])

        # 3.2 Modules
        moduleDeclarations = "\t// self-composed modules\n"

        moduleDeclarations += selfCompositionModuleInstantiation(CONF.module, "left", l_r_inputs)
        moduleDeclarations += selfCompositionModuleInstantiation(CONF.module, "right", l_r_inputs)
        productCircuit_base = productCircuit_base.replace(MODULE_DECLARATION_PLACEHOLDER, moduleDeclarations)
        productCircuit_inductive = productCircuit_inductive.replace(MODULE_DECLARATION_PLACEHOLDER, moduleDeclarations)
    else:
        print(f"The product circuit template at {CONF.prodCircuitTemplate} does not contain a placeholder {MODULE_DECLARATION_PLACEHOLDER}")
        exit(1)


    # Verification for base case
    # 4. Low-equivalence constraints
    if INITIAL_STATE_PLACEHOLDER in productCircuit_base:
        initial_state = satisfaction_of_initial_state_constraints(initial_state_constraints.get_combined_name(), initial_state_constraints) + "\n"
        productCircuit_base = productCircuit_base.replace(INITIAL_STATE_PLACEHOLDER, initial_state)


    # 5. State invariants constraints

    state_inv_ctr = VerilogConstructor()

    state_inv_ctr.add_comment("State Assumptions")
    selfCompositionStateInvariant(state_assumption_vars.get_combined_name(), state_assumption_vars, "inv", state_inv_ctr)

    self_composition_inductive_state_invariant(inductive_state_invariants_vars.get_combined_name(), inductive_state_invariants_vars, "provable_inv", state_inv_ctr)
        
    if STATE_INVARIANT_PLACEHOLDER in productCircuit_base:
        productCircuit_base = productCircuit_base.replace(STATE_INVARIANT_PLACEHOLDER, state_inv_ctr.to_string())

    if STATE_INVARIANT_PLACEHOLDER in productCircuit_inductive:
        productCircuit_inductive = productCircuit_inductive.replace(STATE_INVARIANT_PLACEHOLDER, state_inv_ctr.to_string())

    
    verification_constr = VerilogConstructor()
    verification_constr.add_comment("\t// contract-equivalence")
    if use_predictor:
        predictions = src_obs_list.parse_predictions()
        selfCompositionObservationPredictionEquivalence(verification_constr, src_obs_list.get_combined_name(), predictions, "src")
    else:
        selfCompositionObservationEquivalence(verification_constr, src_obs_list.get_combined_name(), src_obs_list, "src")
        

    verification_constr.add_comment("\t// verification assertion")
    selfCompositionObservationEquivalence(verification_constr, trg_obs_list.get_combined_name(), trg_obs_list, "trg")

    
    if VERIFICATION_CONDITIONS_PLACEHOLDER in productCircuit_base:
        composition_code = selfCompositionCycleDelayedCheck(src_obs_list, trg_obs_list, initial_state_constraints, state_assumption_vars, inductive_state_invariants_vars, "base")
        productCircuit_base = productCircuit_base.replace(VERIFICATION_CONDITIONS_PLACEHOLDER, verification_constr.to_string() + composition_code)
    else:
        assert False, "No placeholder"

    if VERIFICATION_CONDITIONS_PLACEHOLDER in productCircuit_inductive:
        composition_code = selfCompositionCycleDelayedCheck(src_obs_list, trg_obs_list, initial_state_constraints, state_assumption_vars, inductive_state_invariants_vars, "inductive")
        productCircuit_inductive = productCircuit_inductive.replace(VERIFICATION_CONDITIONS_PLACEHOLDER, verification_constr.to_string() + composition_code)
    else:
        assert False, "No placeholder"
    
    base_ver_env.add_file(CONF.prodCircuitTemplate.replace(".temp", "_verification.temp"), productCircuit_base)
    ind_ver_env.add_file(CONF.prodCircuitTemplate.replace(".temp", "_verification.temp"), productCircuit_inductive)


@typechecked
def describe_module(main_module_additions: VerilogConstructor, obs_dict: PreparedObservationList|InitialStateConstraintList) -> None:
    for obs_atom in obs_dict.get_all_blocks():
        main_module_additions.add(VBuild.declare_wire(obs_atom.var, obs_atom.expr, obs_atom.width))

####
#### Helper variabels for yosys comamnds
####


####
#### Helper functions for verification
#### 

@typechecked
def inlineObservations(main_module_additions: VerilogConstructor, observations: ObservationList, prefix: str) -> PreparedObservationList:
    obs_list = initObservations(observations, prefix)
    describe_module(main_module_additions, obs_list)
    return obs_list

@typechecked
def inline_initial_state_vars(main_module_additions: VerilogConstructor, variables, combined_name: str, prefix: str) -> InitialStateConstraintList:
    vars_dict = init_initial_state_vars(variables, combined_name, prefix)

    describe_module(main_module_additions, vars_dict)
    return vars_dict

@typechecked
def inlinePipelineInvs(main_module_additions: VerilogConstructor, invariants: ObservationList, prefix: str) -> PreparedObservationList:
    invs_list = initObservations(invariants, prefix)

    describe_module(main_module_additions, invs_list)
    return invs_list


####
#### Main verification routine
####

@typechecked
def precomputing(srcObservations: ObservationList, trgObservations: ObservationList, state_assumptions: ObservationList, inductive_state_invariant: ObservationList, delayed_check_str: str, common_env: VerificationEnvironment, base_ver_env: VerificationEnvironment, ind_ver_env: VerificationEnvironment, usePredictor):
    main_module_additions = VerilogConstructor()

    assert delayed_check_str == "delayedcheck", "I think that what this refers to"
    state = CONF.state

    log("START")

    if  CONF.do_inductive_invariant_verification:
        trgObservations = ObservationList(combined_name=trgObservations.combined_name)
        srcObservations = ObservationList(combined_name=srcObservations.combined_name)

    log("Inline target observations")
    trg_obs_var = inlineObservations(main_module_additions, trgObservations, "obs_trg")

        ## 3. inline source observations
    log("Inline src observations")
    srcObsVar = inlineObservations(main_module_additions, srcObservations, "obs_src")

    ## 4. inline state variables
    log("Inline state variables")
    initial_state_constraints = inline_initial_state_vars(main_module_additions, state, "init_state_constraints", "state_trg")


    ## 5. inline state invariants
    state_assumption_vars = PreparedObservationList(state_assumptions.get_combined_name())
    state_assumption_vars = inlinePipelineInvs(main_module_additions, state_assumptions, "state_assumption")

    inductive_state_invariant_vars = PreparedObservationList(inductive_state_invariant.get_combined_name())
    inductive_state_invariant_vars = inlinePipelineInvs(main_module_additions, inductive_state_invariant, "provable_inv")
    
    common_top_module_path = common_env.target_path() / CONF.moduleFile
    with open(common_top_module_path, "r") as f:
        lines = f.readlines()

    matches = [i for i, line in enumerate(lines) if "endmodule" in line]
    if len(matches) != 1:
        raise RuntimeError(f"Expected exactly one 'endmodule' line in {common_top_module_path}, found {len(matches)}")

    lines.insert(matches[0], main_module_additions.to_string() + "\n")

    with open(common_top_module_path, "w") as f:
        f.writelines(lines)


    ## 6. Create product circuit
    log("Create product circuit")
    constructProductCircuit(common_env, base_ver_env, ind_ver_env, srcObsVar, trg_obs_var, initial_state_constraints, state_assumption_vars, inductive_state_invariant_vars, CONF.clockInput, delayed_check_str, usePredictor)

    ## 8. verify contract satisfaction





@typechecked
def verify(specific_env: VerificationEnvironment, trgObservations: ObservationList, case_name: str, filtertype: str, vcd_analyzer: VCDAnalyzer, first_run: bool) -> tuple[str, PreparedObservationList]:
    if CONF.do_inductive_invariant_verification:
        observation_prefix = "inductive_state_invariant"
        suffix = "provable_inv"
        wire_name = "inductive_state_invariant"
    else:
        observation_prefix = "obs_trg"
        suffix = "trg"
        wire_name = "trg_equiv"
    print("Starting Verification")
 
    obs_list = initObservations(trgObservations, observation_prefix)
 
    new_goal = ""
    if len(obs_list.observations) > 0:
        new_goal += "\twire {} = {} ;\n".format(wire_name, VBuild.build_and([rename_dot("{}_{} ".format(obs.id, suffix)) for obs in obs_list.get_observation_list()]))

    replaced_goal = False
    prod = ""
    GOAL_DECL = re.compile(rf"^\s*wire\s+{re.escape(wire_name)}\s*=")
    with open(specific_env.target_path() / "prod_verification.temp", "r") as f:
        lines = f.readlines()
        for line in lines:
            if GOAL_DECL.match(line):
                assert not replaced_goal, "Goal of the verification should only be replaced once"
                prod += new_goal
                replaced_goal = True
            else: 
                prod += line
    assert replaced_goal, "Check that replace happened as expected"
    specific_env.add_file("prod_verification.temp", prod)


    # 2. run the BMC to get a ctx or pass
    log("Verification")
    verifMode="yosys-smt"
    targetName = CONF.prodCircuitTemplate.replace(".temp", "")
    assert verifMode == "yosys-smt", "The only supported mode"
    if verifMode == "yosys-smt":
        log(f"Verification with {verifMode}")
        log("SMTLib encoding")
        ## Create smtlib encoding with yosys
        time3 = datetime.now()
        yosys_cmd_manager = YosysCommandManager(logfile = specific_env.target_path() / "log_file.log")
        yosys_cmd_manager.add_read_slang(["{}/.../*.v".format(specific_env.target_str()), "{}/.../*.sv".format(specific_env.target_str()), "{}/prod_verification.temp".format(specific_env.target_str()), "-I", "{}/...".format(specific_env.target_str())], top=targetName)

        yosys_cmd_manager.add_proc_no_rom()
        yosys_cmd_manager.add_flattening()
        yosys_cmd_manager.add_string_pass("clockgate2ce")
        yosys_cmd_manager.add_string_pass("tee -q stuttering {} stuttering_left left".format(targetName))
        yosys_cmd_manager.add_string_pass("tee -q stuttering {} stuttering_right right".format(targetName))
        yosys_cmd_manager.add_opt()

        for yosys_pass in CONF.yosysSMTPreprocessing:
            yosys_cmd_manager.add_string_pass(yosys_pass)
        yosys_cmd_manager.add_split_cells_pass()
        yosys_cmd_manager.export_to_smt2("{}/{}.smt".format(specific_env.target_str(), targetName), with_wires=True)
        script_path = "{}/yosys-verification.script".format(specific_env.target_str())
        yosys_cmd_manager.run_from_script(script_path)
 
        time4 = datetime.now()
        logtimefile("\n\t\tTime for generating prod.smt: "+ str((time4- time3).seconds))
        log("Bounded model checking")
        cmd = [CONF.yosysBMCPath, "-s", CONF.yosysBMCSolver]
        assert filtertype == "delayedcheck", "The only filtertype that is implemented"
        # both checks are delayed until after the lookahead
        # This ensures that assertions are only checked when the CYCLE_NUM == CONF.lookAhead
        if CONF.do_inductive_invariant_verification:
            if case_name == "base":
                cmd += ["-t", "1"]
            elif case_name == "inductive":
                cmd += ["-t", "1:2"]
            else:
                assert False, "case must be base or inductive"
        else:
            cmd += ["-t", "{}:{}".format(int(CONF.lookAhead), int(CONF.lookAhead) + 1)]
        
        cmd += ["--dump-vlogtb" , "{}/{}_tb.v".format(specific_env.target_str(), targetName)] 
        cmd += ["--dump-smtc", "{}/{}_smtc".format(specific_env.target_str(), targetName)]
        cmd += ["--dump-vcd", str(vcd_analyzer.give_file_name())]
        cmd += ["--noinit"]
        if first_run:
            cmd += ["--presat"]
            cmd += ["--track-assumes"]
            cmd += ["--minimize-assumes"]
        else:
            cmd += ["--noincr"]
        cmd += ["--noprogress"]

        cmd += ["{}/{}.smt".format(specific_env.target_str(), targetName)]
        output = run_process(cmd, CONF.verbose_verification, env = bmc_env())
        time5 = datetime.now()
        logtimefile("\n\t\tTime for BMC: "+ str((time5 - time4).seconds))

        if "Status: PREUNSAT" in output:
            msg = (f"The assumptions of the {case_name} case are unsatisfiable (yosys-smtbmc reported PREUNSAT).\n")
            log("Verification aborted: assumptions are unsatisfiable")
            logfile("\n\t" + msg)
            print(msg)
            exit(1)

        elif "Status: FAILED" in output:
            tb_file = "{}/{}_tb.v".format(specific_env.target_str(), targetName)
            log("Verification FAILED")
            vcd_analyzer.split_left_right()
            export_counter_example(tb_file, vcd_analyzer)
            tb_file_path = Path(tb_file)
            tb_file_path.unlink()
            return "FAIL", obs_list

        elif "Status: PASSED" in output:
            log("Verification PASSED")
            return "PASS", obs_list
        else:
            print("Unknown verification result")
            exit(1)


