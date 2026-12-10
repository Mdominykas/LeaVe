from __future__ import absolute_import
from __future__ import print_function
from pathlib import Path
from typing import List

from typeguard import typechecked
from config import CONF
from datetime import datetime

from observations import ObservationList
from util import *
from verification import precomputing
from verification_environment import VerificationEnvironment

ctr = 0

def log(msg):
    global ctr
    if CONF.verbose_preprocessing:
        print(f">>> Preprocessing {ctr}) {msg}")
        ctr += 1


@typechecked
def expandArrays(folder: str, toExpand: list[dict]) -> None:
    print("toExpand = ", toExpand)
    print("folder is: ", folder)
    for v in toExpand:
        path = Path(folder) / v["filename"]
        print("will try to open: ", str(path))
        
        if not path.exists():
            # recursively searches for such a file
            matches = list(Path(folder).rglob(v["filename"]))
            assert len(matches) == 1, f"expected exactly one {v['filename']} under {folder}, found {matches}"
            path = matches[0]
            
        src = path.read_text()
        assert src.count("endmodule") == 1, f"{path} must contain exactly one module"

        arr = v["array"]
        if arr[0] == "\\":
            arr = arr[1:]
        if v.get("mult") == "true":
            # I will try to remove this part and fix it later after everything starts working
            block = ""
            # auto-discovered memory: one wire per word, for the per-word invariants
            # assert arr[0] != "\\"
            # width, size = int(v["width"]), int(v["size"])
            # block = "".join(f"\twire [{width-1}:0] {arr}_{k};\n\tassign {arr}_{k} = {arr}[{k}];\n"
            #                 for k in range(size))

        else:
            # config entry: one flat wire for the whole array, word 0 in the low bits
            print("processinsiu:", v)
            assert arr[0] != "\\"
            assert "$$" not in v["var"], f"per-word config entries are no longer supported: {v}"
            width, size = int(v["i"]), int(v["j"])
            words = ", ".join(f"{arr}[{k}]" for k in reversed(range(size)))
            block = f"\twire [{width*size-1}:0] {v['var']};\n\tassign {v['var']} = {{{words}}};\n"

            block += "".join(f"\twire [{width-1}:0] {arr}_{k};\n\tassign {arr}_{k} = {arr}[{k}];\n" for k in range(size))
            

        path.write_text(src.replace("endmodule", block + "endmodule"))


@typechecked
def preprocessing(common_env: VerificationEnvironment, base_ver_env: VerificationEnvironment, ind_ver_env: VerificationEnvironment, to_expand: List[dict], src_observations: ObservationList, invariant: ObservationList, state_assumptions: ObservationList, inductive_state_invariant: ObservationList, delayed_check_str: str, usePredictor: bool):
    assert delayed_check_str == "delayedcheck", "I think that what this refers to"

    ## 1. Expanding arrays
    if to_expand:
        log(f"Expanding arrays in {CONF.module}")
        expandArrays(common_env.target_str(), to_expand)

    
    precomputing(src_observations, invariant, state_assumptions, inductive_state_invariant, delayed_check_str, common_env, base_ver_env, ind_ver_env, usePredictor)
    time1 = datetime.now()
    
    base_ver_env.copy_actual_code()
    ind_ver_env.copy_actual_code()
    time2 = datetime.now()
    logtimefile("\n\t\tTime for renaming the flattened product circuit: "+ str((time2- time1).seconds))