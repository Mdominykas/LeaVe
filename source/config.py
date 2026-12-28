from typeguard import typechecked



## Config
class ConfCls:
    # input/output information
    codeFolder: str = "" # folder with Verilog sources
    outFolder: str = "" # target folder for intermediate data
    prodCircuitTemplate: str = ""
    clockInput: str = ""
    initRegister: str = ""
    lookAhead: str = ""
    usePredictor: bool = False
    readSlangFlags = []

    customRead: str = ""

    # Backends
    yosysPath: str = ""
    yosysBMCPath : str = ""
    yosysAdditionalModules = []
    yosysBMCSolver: str = "yices"
    yosysBMCSolverDir: str = ""
    yosysSMTPreprocessing  = ["async2sync","dffunmap"] 
    ## alternatives can be ["clk2fflogic"] or ["dffunmap"] or ["async2sync", "dffunmap"]

    yosysCtxCycle = "cycle"
    yosysCtxClock = "clock"
    yosysCtxUUT = "UUT"
    yosysOpt: str = "opt"
    yosysCtxDisplayAtEdge : bool = True

    # iverilog and vpp
    iverilogPath: str = ""
    vvpPath: str = ""

    # product circuit
    selfCompositionEquality: str = "=="
    selfCompositionInequality: str = "!="

    # root module for analysis
    module: str = ""
    moduleFile: str = ""
    maxinstruction: str = ""
    retirepredicate: str = ""
    memoryList = []

    # output
    outputformat = ""

    #invariant
    invariant = []
    invariantExclude = []   # fnmatch patterns; generated candidates that match are dropped
    stateInvariant = []
    inductiveStateInvariant = []

    # observations
    srcObservations = []
    trgObservations = []
    filteredSrcObservations = []

    #predicates
    predicateRetire = []
    
    # visible state
    state = []
    extrastate = []

    # inputs
    inputs = []

    # preprocessing
    expandArrays = []

    verbose_preprocessing = True
    verbose_verification = True
    verbose_counterexample_checking = True
    verbose_external_processes = True

    do_inductive_invariant_verification = None

    minimize_failing_assumptions = True

    # On unsatisfiable assumptions, say which ones conflict (slower checks); also --trackAssumes
    track_assumes: bool = False
    # Write a VCD of every counterexample (exports all wires, so loading and each counterexample get slower); also --dumpVcd
    dump_vcd: bool = False
    # Check the candidates (inductive case: at step 0) and the goal as facts inside push/pop, not as assumptions
    hypothesis_as_facts: bool = True
    # Products of two non-constant terms at least this many bits wide become an uninterpreted function, the same in both
    # copies (0: none); see Solver.mul_as_uf
    mul_as_uf: int = 32

    def set(self, name, value):
        options = {
            'selfCompositionEquality': ['==', '==='],
            'selfCompositionInequality': ['!=', '!==']
        }

        if self.__getattribute__(name) is None:
            print(f"Error: Unknown configuration variable {name}.\n"
                  f"It's likely a typo in the configuration file.")
            exit(1)
        if type(self.__getattribute__(name)) != type(value):
            print(f"Error: Wrong type of the configuration variable {name}.\n"
                  f"It's likely a typo in the configuration file.")
            exit(1)

        # value checks
        # TODO: would be great to have more of these
        if options.get(name, '') != '' and value not in options[name]:
            print(f"Error: Unknown value '{value}' of configuration variable '{name}'")
            exit(1)

        self.__setattr__(name, value)


CONF = ConfCls()