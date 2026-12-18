from __future__ import absolute_import
from __future__ import print_function
from fnmatch import fnmatchcase
from pathlib import Path
import time
from typing import List

from typeguard import typechecked
from config import CONF
from observations import Observation, ObservationList, PreparedObservationList
from rtl_parts import RTLMemory
from util import *

from config import CONF
from verification_environment import VerificationEnvironment
from yosys_cmd_manager import YosysCommandManager

@typechecked
def initInvariant(common_env: VerificationEnvironment, filtertype) -> tuple[List[dict], ObservationList]:
    yosys_cmd_manager = YosysCommandManager(logfile = common_env.target_path() / "log_file.log")
    memories, variables = yosys_cmd_manager.show_regs_mems_workflow(common_env.target_str(), CONF.module)

    invariant: ObservationList = ObservationList(combined_name = "trg_equiv")
    to_expand = []

    flat = {e["array"] for e in CONF.expandArrays}
    for mem in memories:
        if mem.id in CONF.memoryList:
            continue

        to_expand.append(mem.to_to_expand())
        if mem.id.split(".")[-1] in flat:
            continue
        for i in range(mem.size):
            obs = mem.to_invariant(i)
            if not any(fnmatchcase(obs.id, p) for p in CONF.invariantExclude):
                invariant.add_observation(obs)
        # for i in range(mem.size):
        #     invariant.add_observation(mem.to_invariant(i))
       
    for var in variables:
        if any(fnmatchcase(var.id, p) for p in CONF.invariantExclude):
            continue
        invariant.add_observation(var.to_invariant())

    new_obs = [Observation.from_dict(d) for d in CONF.predicateRetire + CONF.trgObservations + CONF.invariant]
    invariant.extend_with_observation(new_obs)
    return to_expand, invariant


@typechecked
def refineInvariant(invariant: ObservationList, diffInvList: list[str]) -> ObservationList:
    ans = ObservationList(combined_name = invariant.combined_name)
    for obs in invariant.observations:
        if (obs.id not in diffInvList):
            ans.add_observation(obs)
    return ans

@typechecked
def doesContainAllObservations(source: ObservationList, target: ObservationList):
    for obs in target.get_observation_list():
        if not obs in source.get_observation_list():
            return False
    return True