from __future__ import annotations
from __future__ import absolute_import
from __future__ import print_function
from pathlib import Path
import os
import re
import shutil
import sys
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
    # No goal here: Solver assumes the candidates at step 0 and checks them at step 1 (base case: checks them at step 0)
    if case_name == "base" and not CONF.minimize_failing_assumptions:
        vc.add(VBuild.assume_property(VBuild.on_cycle(0, initial_state_constraints.get_combined_name())))
    if not CONF.do_inductive_invariant_verification:
        vc.add(VBuild.assume_property(src_obs_list.get_combined_name()))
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





class Solver:
    """Checks the candidates of one case (base or inductive) in one solver process, through smtio.py,
    the library yosys-smtbmc is built on. prod.smt is built and loaded once and unrolled like
    `yosys-smtbmc --noinit -t L:L+1` (inductive invariants: -t 1 / -t 1:2). Each check() only adds a
    goal for the candidates that are still alive, so the solver keeps what it learned."""

    @typechecked
    def __init__(self, specific_env: VerificationEnvironment, case_name: str, invariant: ObservationList, vcd_analyzer: VCDAnalyzer):
        self.suffix = "provable_inv" if CONF.do_inductive_invariant_verification else "trg"
        self.top = targetName = CONF.prodCircuitTemplate.replace(".temp", "")
        self.vcd_analyzer = vcd_analyzer
        log("SMTLib encoding")
        ## Create smtlib encoding with yosys
        time3 = datetime.now()
        yosys_cmd_manager = YosysCommandManager(logfile = specific_env.target_path() / "log_file.log")
        yosys_cmd_manager.add_read_slang(["{}/.../*.v".format(specific_env.target_str()), "{}/.../*.sv".format(specific_env.target_str()), "{}/prod_verification.temp".format(specific_env.target_str()), "-I", "{}/...".format(specific_env.target_str())], top=targetName)
        # Nothing asserts the candidate wires anymore: without keep, opt removes their drivers
        yosys_cmd_manager.add_string_pass("setattr -set keep 1 {}/w:*_{}".format(targetName, self.suffix))
        yosys_cmd_manager.add_proc_no_rom()
        yosys_cmd_manager.add_flattening()
        yosys_cmd_manager.add_string_pass("clockgate2ce")
        if int(CONF.lookAhead) > 1:
            yosys_cmd_manager.add_string_pass("tee -q stuttering {} stuttering_left left".format(targetName))
            yosys_cmd_manager.add_string_pass("tee -q stuttering {} stuttering_right right".format(targetName))
        yosys_cmd_manager.add_opt()

        for yosys_pass in CONF.yosysSMTPreprocessing:
            yosys_cmd_manager.add_string_pass(yosys_pass)
        yosys_cmd_manager.add_split_cells_pass()
        yosys_cmd_manager.export_to_smt2("{}/{}.smt".format(specific_env.target_str(), targetName), with_wires=CONF.dump_vcd)
        script_path = "{}/yosys-verification.script".format(specific_env.target_str())
        yosys_cmd_manager.run_from_script(script_path)
 
        time4 = datetime.now()
        logtimefile("\n\t\tTime for generating prod.smt: "+ str((time4- time3).seconds))

        # smtio.py lies next to yosys-smtbmc; this is how yosys-smtbmc finds it
        bmc_dir = os.path.dirname(os.path.realpath(shutil.which(CONF.yosysBMCPath)))
        sys.path += [bmc_dir + "/share/python3", bmc_dir + "/../share/yosys/python3"]
        import smtio
        self.MkVcd = smtio.MkVcd
        os.environ["PATH"] = bmc_env()["PATH"]
        opts = smtio.SmtOpts()
        opts.solver, opts.timeinfo = CONF.yosysBMCSolver, False
        self.smt = smtio.SmtIo(opts=opts)
        self.mul_widths = set()  # see mul_as_uf
        if CONF.track_assumes:
            self.smt.smt2_options[":produce-unsat-assumptions"] = "true"
        with open("{}/{}.smt".format(specific_env.target_str(), targetName)) as f:
            for line in f:
                self.smt.write(self.mul_as_uf(line) if CONF.mul_as_uf and "(bvmul " in line else line)

        # Base case: the candidates must hold at step 0. Inductive case: assumed at step 0, checked at step 1.
        self.goal_step = 1 if case_name == "inductive" else 0
        self.steps = 1 + (self.goal_step if CONF.do_inductive_invariant_verification else int(CONF.lookAhead))
        for k in range(self.steps):
            self.smt.write(f"(declare-fun s{k} () |{targetName}_s|)")
            self.smt.write(f"(assert (and (|{targetName}_h| s{k}) (not (|{targetName}_is| s{k}))))")
            if k > 0:
                self.smt.write(f"(assert (|{targetName}_t| s{k - 1} s{k}))")
            if not CONF.track_assumes:
                self.smt.write(f"(assert (|{targetName}_u| s{k}))")
        # Inductive case: a candidate that is a whole memory flattened by expandArrays (imem_flat =
        # {imem[1023], ..., imem[0]}) is checked as left = right on the SMT arrays. Through the flat wire's
        # 1024 one-word reads, yices links each read of the memory to the words one lemma at a time.
        flat = {e["var"]: e for e in CONF.expandArrays if "var" in e}
        mems = self.smt.modinfo[targetName].memories
        self.arrays = {}
        for obs in invariant.get_observation_list() if self.goal_step == 1 else []:
            path, _, var = obs.attrs[0].value.strip().rpartition(".") if len(obs.attrs) == 1 else ("", "", "")
            mem = (path + "." if path else "") + flat[var]["array"] if var in flat else ""
            info = mems.get("left." + mem)  # (address bits, width, ...)
            if obs.cond == "1" and info and (2 ** info[0], info[1]) == (int(flat[var]["j"]), int(flat[var]["i"])):
                self.arrays[obs.id] = mem
        logfile("".join(f"\n\t{id} is checked as the SMT arrays left.{m} = right.{m}\n" for id, m in self.arrays.items()))
        # Literals assumed in every check: with --trackAssumes one per assume statement (like
        # yosys-smtbmc --track-assumes), and in the inductive case one for all candidates at step 0
        self.count = 0
        self.scoped = False  # True while the last check's push/pop scope is open
        tracked = self.smt.modinfo[targetName].assumes.items() if CONF.track_assumes else []
        self.assumes = {desc: self.literal(" ".join(f"(|{u}| s{k})" for k in range(self.steps))) for u, desc in tracked}
        self.active = self.hypothesis([obs.id for obs in invariant.get_observation_list()])
        self.smt.smt2_assumptions = {**{"the candidates at step 0": lit for lit in self.active}, **self.assumes}
        if self.smt.check_sat() == "unsat":  # = yosys-smtbmc --presat
            msg = f"The assumptions of the {case_name} case are unsatisfiable"
            msg += ", these conflict:\n\t" + "\n\t".join(self.smt.get_unsat_assumptions(minimize=True)) if CONF.track_assumes else " (--trackAssumes shows which ones conflict)"
            logfile("\n\t" + msg)
            self.close()
            exit(msg)
        # The candidates at the goal step, internalized once here: what yices first internalizes inside a
        # check's push/pop scope is dropped at its pop. The first check switches this literal off.
        self.active.append(self.literal(" ".join(self.wire(obs.id, self.goal_step) for obs in invariant.get_observation_list())))
        logtimefile("\n\t\tTime for loading prod.smt into the solver: "+ str((datetime.now() - time4).seconds))
        self.stats = self.read_stats()

    @typechecked
    def literal(self, terms: str) -> str:
        """A new Boolean literal that implies all terms"""
        self.count += 1
        lit = "|literal {}|".format(self.count)
        self.smt.write(f"(declare-fun {lit} () Bool)")
        self.smt.write(f"(assert (=> {lit} (and true true {terms})))")
        return lit

    @typechecked
    def wire(self, id: str, step: int) -> str:
        if id in self.arrays:
            return "(= (|{0}_m left.{1}| s{2}) (|{0}_m right.{1}| s{2}))".format(self.top, self.arrays[id], step)
        return "(|{}_n {}| s{})".format(self.top, rename_dot("{}_{}".format(id, self.suffix)).lstrip("\\"), step)

    STATS = ["conflicts", "decisions", "boolean-propagations", "restarts", "egraph-final-checks",
             "egraph-interface-lemmas", "array-update1-axioms", "array-update2-axioms"]
    # yices zeroes these at every check-sat (start_search), so they count the last check only;
    # the other STATS count since yices started
    PER_CHECK = {"conflicts", "decisions", "restarts", "egraph-final-checks", "egraph-interface-lemmas"}


    def read_stats(self) -> dict:
        """yices' counters from (get-info :all-statistics), see PER_CHECK; {} for other solvers"""
        if CONF.yosysBMCSolver != "yices":
            return {}
        self.smt.write("(get-info :all-statistics)")
        return {k: float(v) for k, v in re.findall(r":([a-z0-9-]+) ([0-9.]+)", self.smt.read())}

    def mul_as_uf(self, line: str) -> str:
        """A product of two non-constant terms of at least CONF.mul_as_uf bits in prod.smt (the core's multiplier,
        cv32e40s_mult: int_result = $signed(op_a) * $signed(op_b), 34 bits) becomes the uninterpreted function
        |mul W|, the same in both copies. Equal operands then give equal products right away, while proving that
        the two copies' bit-level multipliers agree (what a check without counterexample, like the last one,
        needs) can take the solver hours. A proof stays valid for the real multiplier; a counterexample can rely
        on a product the real multiplier never gives, which costs at most a candidate that would have held."""
        stmt = self.smt.parse(line.split(";")[0])  # (define-fun |prod#N| ((state |prod_s|)) (_ BitVec W) (bvmul a b))
        body, width = stmt[-1], stmt[-2][-1]
        if body[0] != "bvmul" or int(width) < CONF.mul_as_uf or any(isinstance(arg, str) and arg.startswith("#") for arg in body[1:]):
            return line  # times a constant, or narrow like (state == 1) * cnt in DIV_CYCLES_LEFT: exact
        if width not in self.mul_widths:  # unroll=False: smtio's unrolling (used for bitwuzla) fails on it
            self.mul_widths.add(width)
            self.smt.write(f"(declare-fun |mul {width}| ((_ BitVec {width}) (_ BitVec {width})) (_ BitVec {width}))", unroll=False)
        body[0] = f"|mul {width}|"
        return self.smt.unparse(stmt)

    @typechecked
    def hypothesis(self, ids: List[str]) -> List[str]:
        """Inductive case: ONE literal for all candidates in ids at step 0, not one per candidate: every
        assumption is a decision level of its own, and yices kept backjumping into thousands of them"""
        return [self.literal(" ".join(self.wire(id, 0) for id in ids))] if self.goal_step == 1 else []


    @typechecked
    def check(self, ids: List[str]) -> List[str]:
        """[] if all candidates in ids hold, otherwise the ones that are false in the counterexample"""
        vcd_file = self.vcd_analyzer.give_file_name()
        time1 = datetime.now()
        if self.scoped:  # the previous check's facts
            self.smt.write("(pop 1)")
        for lit in self.active:  # the previous check's literals: switch them off for good
            self.smt.write(f"(assert (not {lit}))")
        wires = [self.wire(id, self.goal_step) for id in ids]
        if CONF.hypothesis_as_facts:
            # Facts, not assumptions (like the old --noincr runs): what yices learns from "the candidates
            # hold at step 0" then becomes plain left = right facts. The next check pops them; yices
            # drops its learned clauses at every pop but keeps the last values as its starting point.
            self.smt.write("(push 1)")
            if self.goal_step == 1:
                self.smt.write("(assert (and true {}))".format(" ".join(self.wire(id, 0) for id in ids)))
            self.smt.write("(assert (not (and true {})))".format(" ".join(wires)))
            self.active, self.scoped = [], True
        else:
            goal = self.literal("(not (and true {}))".format(" ".join(wires)))
            self.active = [*self.hypothesis(ids), goal]
        self.smt.smt2_assumptions = dict(enumerate([*self.active, *self.assumes.values()]))
        result = self.smt.check_sat(["sat", "unsat"])
        time2 = datetime.now()
        logtimefile("\n\t\tTime for BMC: "+ str((time2 - time1).seconds))
        stats = self.read_stats()
        if stats:
            logtimefile("\n\t\tSolver work: " + ", ".join(f"{k} {stats[k] - (0 if k in self.PER_CHECK else self.stats.get(k, 0)):.0f}" for k in self.STATS if k in stats) + f", memory {stats.get('mem-usage', 0):.0f} MB")
        self.stats = stats
        if result == "unsat":
            return []
        self.write_counterexample(vcd_file)
        failing = [id for id, value in zip(ids, self.smt.get_list(wires)) if value == "false"]
        print(f"Candidates fail at step {self.goal_step}, differing: {failing}")
        logtimefile("\n\t\tTime for analyzing counterexample: "+ str((datetime.now() - time2).seconds))
        return failing

    @typechecked
    def write_counterexample(self, vcd_file: Path):
        """counterexamples/N_left and N_right with the register values at step 0, and with --dumpVcd
        the VCD yosys-smtbmc --dump-vcd wrote (without memories), split into left/right"""
        info = self.smt.modinfo[self.top]
        registers = [n for n in sorted(info.registers) if not n.startswith("$")]
        values = self.smt.get_net_bin_list(self.top, [[n] for n in registers], "s0")
        export_counter_example({n: int(bits, 2) for n, bits in zip(registers, values)}, self.vcd_analyzer)
        if not CONF.dump_vcd:
            return
        nets = [n for n in sorted(info.wsize) if not n.startswith("$")]
        with open(vcd_file, "w") as f:
            vcd = self.MkVcd(f)
            for n in nets:
                vcd.add_net([self.top, n], info.wsize[n])
            for k in range(self.steps):
                vcd.set_time(k)
                for n, bits in zip(nets, self.smt.get_net_bin_list(self.top, [[n] for n in nets], f"s{k}")):
                    vcd.set_net([self.top, n], bits)
            vcd.set_time(self.steps)
        self.vcd_analyzer.split_left_right()

    def close(self):
        self.smt.p_close()  # needed: smtio kills the whole process group if it is deleted with the solver running
