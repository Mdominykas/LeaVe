import json
import tempfile
from pathlib import Path

from config import CONF
from expr_parser import collectVars
from yosys_cmd_manager import YosysCommandManager


def print_suggested_prod_template(logfile) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        yosys = YosysCommandManager(logfile = logfile)
        if CONF.customRead:
            yosys.add_custom_read(str(Path(CONF.codeFolder).resolve()))
        yosys.set_top_of_hierarchy(CONF.module)
        yosys.add_proc_no_rom()
        yosys.add_string_pass(f"write_json {tmp}/ports.json")
        yosys.run_from_script(f"{tmp}/ports.script")
        with open(f"{tmp}/ports.json") as f:
            ports = json.load(f)["modules"][CONF.module]["ports"]

    declared_wires = {CONF.initRegister, "stuttering_left", "stuttering_right"}
    inputs, wires = {CONF.clockInput: 1}, {}
    for entry in CONF.inputs:
        port = ports.get(entry["id"])
        width = len(port["bits"]) if port else 1
        target = wires if port and port["direction"] == "output" else inputs
        for value in (entry["valueLeft"], entry["valueRight"]):
            for name in collectVars(str(value)) - declared_wires:
                target.setdefault(name, width)

    def declare(kind: str, name: str, width: int) -> str:
        return f"{kind} [{width - 1}:0] {name}" if width > 1 else f"{kind} {name}"

    print("/" * 80)
    print(f"module {CONF.prodCircuitTemplate.replace('.temp', '')} (")
    print(",\n".join("    " + declare("input", n, w) for n, w in inputs.items()))
    print(");")
    for n, w in wires.items():
        print(f"    {declare('wire', n, w)};")
    for placeholder in ("//**Wire declarations**//", "//**Init register**//", "//**Stuttering Signal**//",
                        "//**Self-composed modules**//", "//**Initial state**//",
                        "//**State invariants**//", "//**Verification conditions**//"):
        print(f"\n{placeholder}")
    print("\nendmodule")
    print("/" * 80)