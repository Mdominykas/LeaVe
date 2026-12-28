# this code is more or less copied from the contract_predictors repository
from pathlib import Path
import subprocess

from subprocess import run, PIPE, STDOUT
from typing import List

from typeguard import typechecked

from config import CONF
from rtl_parts import RTLMemory, RTLVariable
from sv_regs_mems import write_regs_mems

class YosysCommand:
    def __init__(self):
        assert False, "base yosys command should not be constructed"

    def to_string(sefl):
        assert False, "base yosys command can not be converted to string"


class StringYosysCommand(YosysCommand):
    def __init__(self, cmd_str):
        self.cmd_str = cmd_str

    def to_string(self):
        return self.cmd_str


# TODO: I can start using this thing instead of manual
class YosysSMTCommandManager:
    def __init__(self, yosys_smtbmc_path):
        self.options = []
        self.set_solver(CONF.yosysBMCSolver)
        self.set_no_init()
        self.yosys_smtbmc_path = yosys_smtbmc_path

    @typechecked
    def set_dump_vcd(self, vcd_file_name: str):
        self.options.append("--dump-vcd")
        self.options.append(vcd_file_name)

    def set_no_init(self):
        self.options.append("--noinit")

    @typechecked
    def set_solver(self, solver_name: str):
        self.options.append("-s")
        self.options.append(solver_name)

    @typechecked
    def set_time_steps(self, step_cnt: int, skip_init: int|None = None):
        self.options.append("-t")
        if skip_init is not None:
            self.options.append("{}:{}".format(skip_init, step_cnt))
        else:
            self.options.append("{}".format(step_cnt))

    @typechecked
    def verify(self, smt_output_file: str, log = True):
        cmd = [self.yosys_smtbmc_path, *self.options, smt_output_file]

        if log:
            print("yosys-smtbmc will run script: \"{}\"".format(cmd))

        here = Path(__file__).resolve().parent
        process = subprocess.run(
            cmd,
            cwd=here,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            )

        if process.stdout:
            if log:
                for line in process.stdout:
                    print(line, end='')  # output lines as they appear
        
        if not log:
            self.process_for_logging = process

        if process.returncode != 0:
            if log:
                print(f"yosys-smtbmc exited with return code {process.returncode}")
                print("standard output was:")
                for line in process.stdout:
                    print(line, end='')
                print("yosys-smtbmc error msgs:")
                if process.stderr:
                    for line in process.stderr:
                        print(line, end='')
            return False
        return True


@typechecked
def make_silent(cmd: str, silent: bool = True, logfile: Path|None = None) -> str:
    if not silent:
        return cmd
    if logfile:
        return "tee -q -a {} {}".format(str(logfile.resolve()), cmd)
    else:
        return "tee -q " + cmd


class YosysCommandManager:
    def __init__(self, logfile: Path|None = None):
        self.cmds = []
        self.preservation_passes = {}
        self.logfile = logfile

    def build_cmd_string(self):
        return " ; ".join([cmd.to_string() for cmd in self.cmds])
    
    def build_script(self):
        return " \n ".join([cmd.to_string() for cmd in self.cmds])

    @typechecked
    def write_script(self, script_path: str):
        with open(script_path , 'w') as f:
            f.write(self.build_script())

    @typechecked
    def run_from_script(self, script_path: str, verbose: bool = True):
        self.write_script(script_path)
        cmd = [CONF.yosysPath]
        cmd.append("-s{}".format(script_path))
        if verbose and CONF.verbose_verification and CONF.verbose_external_processes:
            print("Execute {}".format(" ".join(cmd) ))

        self.logfile.unlink(missing_ok = True)

        o_ = run(cmd, stdout = PIPE, stderr = STDOUT)

        output = o_.stdout.decode("utf-8")

        if verbose and CONF.verbose_verification and CONF.verbose_external_processes:
            print(output)

        if o_.returncode != 0:
            print("script was: ", self.build_script())
            print(o_.stdout.decode("utf-8") + "\n----- stderr -----\n" + o_.stderr.decode("utf-8") if o_.stderr else "" + "--------------------\nFull output in: " + str(self.logfile.resolve()))
        assert o_.returncode == 0, "Command failed with exit code {}: {}".format(o_.returncode, " ".join(cmd))

    @typechecked
    def add_string_pass(self, yosys_pass: str, silent: bool = True):
        self.cmds.append(StringYosysCommand(make_silent(yosys_pass, silent, self.logfile)))

    @typechecked
    def add_hierarchy_with_top(self, top_module: str):
        cmd = "hierarchy -top {}".format(top_module)
        self.cmds.append(StringYosysCommand(make_silent(cmd, True, self.logfile)))

    @typechecked
    def add_read_slang(self, files: List[str], top: str|None = None):
        top_flag = "--top {} ".format(top) if top else ""
        cmd = "read_slang --allow-genblk-reference --allow-use-before-declare --no-proc {}{} {}".format(top_flag, " ".join(files), " ".join(CONF.readSlangFlags))
        self.cmds.append(StringYosysCommand(make_silent(cmd, False, self.logfile)))

    def add_flattening(self):
        self.cmds.append(StringYosysCommand("flatten"))

    @typechecked
    def add_proc_no_rom(self, silent: bool = True):
        cmd = "proc -norom"
        self.cmds.append(StringYosysCommand(make_silent(cmd, silent, self.logfile)))

    def fix_multi_clock(self):
        self.cmds.append(StringYosysCommand("async2sync ; dffunmap"))

    @typechecked
    def add_proc(self, silent:bool = True):
        self.cmds.append(StringYosysCommand(make_silent("proc", silent, self.logfile)))
    
    def add_set_undef(self):
        self.cmds.append(StringYosysCommand("setundef -anyconst -params"))

    @typechecked
    def add_opt(self, silent: bool = True):
        # before, it had -keepdc. That might be useful for cv32e40s
        self.cmds.append(StringYosysCommand(make_silent(CONF.yosysOpt, silent, self.logfile)))

    def add_techmap(self):
        self.cmds.append(StringYosysCommand("techmap"))

    def add_check(self, output_file=None, assert_errors=False):
        cmd = "check"
        if output_file is not None:
            cmd = "tee -q -o {} check".format(output_file)

        if assert_errors:
            cmd = cmd + " -assert"
        
        self.cmds.append(StringYosysCommand(cmd))

    def add_assert(self, assert_wire: str, assert_cond=None):
        assert isinstance(assert_wire, str)

        if assert_cond is None:
            assert_cmd = ""
        else:
            assert isinstance(assert_cond, str)
            assert_cmd = "-if " + assert_cond
        self.cmds.append(StringYosysCommand("add -assert " + assert_wire + " " + assert_cmd))


    def add_assume(self, assume_wire: str, assume_cond=None):
        assert isinstance(assume_wire, str)
        if assume_cond is None:
            assume_cmd = ""
        else:
            assert isinstance(assume_cond, str)
            assume_cmd = "-if " + assume_cond
        cmd_str = "add -assume " + assume_wire + " " + assume_cmd
        self.cmds.append(StringYosysCommand(cmd_str))


    def add_equality_wire(self, name: str, left_wire: str, right_wire: str, signed=False):
        assert isinstance(name, str) and isinstance(left_wire, str) and isinstance(right_wire, str)
        cmd_str = "add_equality_check {} {} {} ".format(name, left_wire, right_wire) + (" --signed " if signed else "")
        self.cmds.append(StringYosysCommand(cmd_str))


    def add_bitwise_negation_wire(self, out_wire_name: str, in_wire_name: str):
        assert isinstance(out_wire_name, str) and isinstance(in_wire_name, str)
        cmd_str = "add_bitwise_negation {} {}".format(out_wire_name, in_wire_name)
        self.cmds.append(StringYosysCommand(cmd_str))


    @typechecked
    def add_and_of_multiple_wires(self, wire_list, out_name: str):
        temporary_file = self.temporary_file_folder.create_file()
        assert isinstance(out_name, str)
        with open(temporary_file, "w") as out:
            out.write(str(len(wire_list)) + "\n")
            for wire in wire_list:
                assert isinstance(wire, str)
                out.write(wire + "\n")

        self.cmds.append(StringYosysCommand("and_of_multiple_wires {} {}".format(str(temporary_file), out_name)))


    @typechecked
    def get_temporary_file(self, extension="") -> Path:
        temporary_file = self.temporary_file_folder.create_file(extension=extension)
        return temporary_file


    # it generates some unreadable verilog code
    @typechecked
    def export_to_verilog(self, file_name: str, selected: bool = False):
        suffix = " -selected " if selected else ""
        self.cmds.append(StringYosysCommand("write_verilog" + " " + suffix + " " + file_name))

    
    def add_split_cells_pass(self):
        self.cmds.append(StringYosysCommand("tee -q splitcells"))

    @typechecked
    def export_to_smt2(self, file_name: str, with_wires:bool=True):
        self.cmds.append(StringYosysCommand("write_smt2 " + (" -wires " if with_wires else "") + file_name))

    @typechecked
    def set_top_of_hierarchy(self, module_name: str):
        cmd = "hierarchy -top {}".format(module_name)
        self.cmds.append(StringYosysCommand(make_silent(cmd, True, self.logfile)))

    def add_custom_read(self, out_folder: str):
        self.add_string_pass(CONF.customRead.replace("{}", out_folder))

    @typechecked
    def add_show_regs_mems_pass(self, out_folder: str, module: str):
        self.add_string_pass("show_regs_mems -o {} {}".format(out_folder, module))

    @typechecked
    def show_regs_mems_workflow(self, out_folder: str, module: str) -> tuple[List[RTLMemory], List[RTLVariable]]:
        print("STARTING SHOW REGS MEMS WORKFLOW")
        write_regs_mems(out_folder, module, ["{}/.../*.v".format(out_folder), "{}/.../*.sv".format(out_folder), "--allow-use-before-declare", "--allow-genblk-reference", "-I", "{}/...".format(out_folder)] + CONF.readSlangFlags)
        memories, variables = [], []
        f = open("{}/regs_mems.dat".format(out_folder))
        for line in f:
            parts = line.split(" ")
            # Memories: name width size filename
            if parts[0] == "Memories":
                id = parts[1]
                if (not id.count("$")) and (not (id.startswith("_") and id.endswith("_"))):
                    width = int(parts[2])
                    size = int(parts[3])
                    filename = (parts[4].replace("\n", "")).split("/")[-1]
                    memories.append(RTLMemory(id, width, size, filename))
            # create the invariants for registers 
            # Registers: name width
            elif parts[0] == "Variables":
                id = parts[1]
                width = int(parts[2])
                if (not id.count("$")) and (not (id.startswith("_") and id.endswith("_"))):
                    variables.append(RTLVariable(id, width))
            elif parts[0] == "Registers":
                # TODO: I don't understand, why this is not being processed. I think it should be useful in some way...
                pass
            else:
                assert False, "I don't expect anything else in that file, but I found: " + line
        f.close()
        print("FINISHED SHOW REGS MEMS WORKFLOW")
        return memories, variables
        