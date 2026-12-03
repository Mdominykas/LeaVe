from __future__ import absolute_import
from __future__ import print_function
from pathlib import Path
import sys
import os
import time
import re

from typeguard import typechecked
from auxilary_variables import AuxVarDict
from config import CONF
from datetime import datetime

from observations import ObservationList, getIndexMetaVariables, replaceIndexMetaVariable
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
def expandArrays(folder: str, toExpand: list[dict], auxVars: AuxVarDict):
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
        if v.get("mult") == "true":
            # auto-discovered memory: one wire per word, for the per-word invariants
            width, size = int(v["width"]), int(v["size"])
            block = "".join(f"\twire [{width-1}:0] {arr}_{k};\n\tassign {arr}_{k} = {arr}[{k}];\n"
                            for k in range(size))
        else:
            # config entry: one flat wire for the whole array, word 0 in the low bits
            assert "$$" not in v["var"], f"per-word config entries are no longer supported: {v}"
            width, size = int(v["i"]), int(v["j"])
            words = ", ".join(f"{arr}[{k}]" for k in reversed(range(size)))
            block = f"\twire [{width*size-1}:0] {v['var']};\n\tassign {v['var']} = {{{words}}};\n"
            auxVars.add_flat_array(arr, v["var"], width * size)

        path.write_text(src.replace("endmodule", block + "endmodule"))


@typechecked
def preprocessing(common_env: VerificationEnvironment, base_ver_env: VerificationEnvironment, ind_ver_env: VerificationEnvironment, to_expand, src_observations: ObservationList, invariant: ObservationList, state_assumptions: ObservationList, inductive_state_invariant: ObservationList, auxVars: AuxVarDict, delayed_check_str: str, usePredictor: bool):
    assert delayed_check_str == "delayedcheck", "I think that what this refers to"

    ## 1. Expanding arrays
    if to_expand != None and len(to_expand) > 0:
        log(f"Expanding arrays in {CONF.module}")
        expandArrays(common_env.target_str(), to_expand, auxVars)

    
    precomputing(src_observations, invariant, state_assumptions, inductive_state_invariant, auxVars, delayed_check_str, common_env, base_ver_env, ind_ver_env, usePredictor)
    time1 = datetime.now()
    
    assert CONF.prodCircuitTemplate == "prod.v", "I think this is the only possible template"

    assert CONF.moduleFile == CONF.module + ".v", "I think this holds, but idk what is written in configs"
    base_ver_env.copy_file(common_env.target_path() / CONF.moduleFile, CONF.moduleFile)
    ind_ver_env.copy_file(common_env.target_path() / CONF.moduleFile, CONF.moduleFile)
    time2 = datetime.now()
    logtimefile("\n\t\tTime for renaming the flattened product circuit: "+ str((time2- time1).seconds))







