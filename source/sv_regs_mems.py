"""Write regs_mems.dat like the show_regs_mems Yosys pass, but from slang's view of the
SystemVerilog source (pyslang is the compiler that read_slang is built on).

Same format and the same names as show_regs_mems, so show_regs_mems_workflow parses the
file unchanged. The differences are on purpose:
- Every fixed-size 1-D unpacked array of bit vectors with indices starting at 0 is a
  Memories line, whether or not Yosys infers a memory for it. Yosys lists the arrays it
  doesn't infer as one flat wire (Variables IOMUX 128), which generated SV can't assign
  to a vector.
- Any other signal that is not a bit vector (unpacked struct, multi-dimensional unpacked
  array, array of structs, array not starting at index 0) is listed per element/field as
  Variables: cfg.mode, m[1][0], sb[0].pc. These names are SV selects, not escaped names.
  Each such signal is reported on stderr.
- Registers are read from the source, not from flip-flop cells: every Variables entry whose
  signal is assigned in an always_ff, always_latch or always @(posedge/negedge ...) block.
  Arrays (Memories lines) are never Registers, as Yosys memories aren't. This can differ
  from Yosys for latches that come from incomplete always @* blocks (Yosys lists them,
  this doesn't), and for signals where a flip-flop drives only part of the wire or several
  flip-flops drive one wire (this lists them; Yosys only lists a flip-flop that drives a
  whole wire). Assignments inside tasks/functions are not followed.
- Function/task locals and automatic variables are not listed.

Usage: write_regs_mems(out_folder, module, [f"{out_folder}/*.v", "--allow-use-before-declare"])

slang expands globs like dir/*.v itself. Give it the same files and shared flags
(-D, -I, --compat, --single-unit, ...) as read_slang, so both see the same design. Leave
out flags only read_slang knows (--no-proc, --no-implicit-memories, --keep-hierarchy, ...):
plain slang rejects them.
"""
import sys
from pathlib import Path

from pyslang import ast, driver
from typeguard import typechecked

Memory = tuple[str, int, int, str]      # name, word width, number of words, declaring file
Entry = tuple[str, int]                 # name, width


@typechecked
def _compile(slang_argv: list[str]) -> tuple[driver.Driver, ast.Compilation]:
    if not any(a.startswith("--timescale") for a in slang_argv):
        slang_argv = slang_argv + ["--timescale", "1ns/1ns"]
    print("running slang with arguments: ", slang_argv)
    assert not any(c.isspace() for a in slang_argv for c in a), "arguments must not contain spaces"
    d = driver.Driver()
    d.addStandardArgs()
    if not d.parseCommandLine(" ".join(["slang", *slang_argv]), driver.CommandLineOptions()):
        raise RuntimeError("bad slang command line: " + " ".join(slang_argv))
    if not d.processOptions() or not d.parseAllSources():
        raise RuntimeError("slang could not parse the sources")
    return d, d.createCompilation()


@typechecked
def _has_edge(timing: ast.TimingControl) -> bool:
    if isinstance(timing, ast.SignalEventControl):
        return timing.edge != ast.EdgeKind.None_
    if isinstance(timing, ast.EventListControl):
        return any(_has_edge(e) for e in timing.events)
    return False


@typechecked
def _is_clocked(block: ast.ProceduralBlockSymbol) -> bool:
    """always_ff, always_latch, or always with posedge/negedge in its event control."""
    kind = block.procedureKind
    if kind in (ast.ProceduralBlockKind.AlwaysFF, ast.ProceduralBlockKind.AlwaysLatch):
        return True
    return (kind == ast.ProceduralBlockKind.Always and isinstance(block.body, ast.TimedStatement)
            and _has_edge(block.body.timing))


@typechecked
def _assigned_signals(lhs: ast.Expression) -> list[ast.Symbol]:
    """The signals an assignment target writes: x, x[i], x[3:0], x.f, {a, b[2]} -> x, x, x, x, a, b."""
    if isinstance(lhs, ast.ConcatenationExpression):
        return [s for op in lhs.operands for s in _assigned_signals(op)]
    while isinstance(lhs, (ast.ElementSelectExpression, ast.RangeSelectExpression,
                           ast.MemberAccessExpression)):
        lhs = lhs.value
    if isinstance(lhs, (ast.NamedValueExpression, ast.HierarchicalValueExpression)):
        return [lhs.symbol]
    return []


@typechecked
def regs_mems(top: str, slang_args: list[str]) -> tuple[list[Memory], list[Entry], list[Entry], list[str]]:
    """Returns (memories, variables, registers, notes) for the design rooted at module top."""
    assert "--top" not in slang_args, "give the top module as the top argument, not in slang_args"
    d, comp = _compile(slang_args + ["--top", top])
    if any(diag.isError() for diag in comp.getAllDiagnostics()):
        d.reportCompilation(comp, quiet=False)        # prints the errors
        raise RuntimeError("slang reported errors (see above)")
    tops = comp.getRoot().topInstances
    assert len(tops) == 1, f"expected the single top module {top}, slang has {[t.name for t in tops]}"
    sm = d.sourceManager
    prefix = tops[0].name + "."

    memories, variables, notes = [], [], []     # variables: (name, width, path of its signal)
    clocked = set()                             # paths of signals assigned in clocked blocks
    seen = set()

    def add_variable(name, width, path):
        assert name not in seen, f"{name} listed twice"
        seen.add(name)
        variables.append((name, width, path))

    def add_integral(name, t, path):
        # a packed struct is listed per field (nested ones too); anything else stays one entry
        if t.kind == ast.SymbolKind.PackedStructType:
            for field in t:
                if field.kind == ast.SymbolKind.Field:
                    add_integral(f"{name}.{field.name}", field.type.canonicalType, path)
        else:
            add_variable(name, t.bitWidth, path)

    def per_leaf(name, t, path):
        t = t.canonicalType
        if t.isIntegral:  # vectors, packed structs/arrays, enums, int
            add_integral(name, t, path)
        elif t.isUnpackedArray and t.hasFixedRange:
            r = t.fixedRange
            for i in range(r.lower, r.upper + 1):
                per_leaf(f"{name}[{i}]", t.arrayElementType, path)
        elif t.isUnpackedStruct:
            for field in t:
                if field.kind == ast.SymbolKind.Field:
                    per_leaf(f"{name}.{field.name}", field.type, path)
        else:                                                # real, string, union, dynamic array, ...
            notes.append(f"not listed: {name} ({t})")

    def collect_assignments(node):
        if isinstance(node, ast.AssignmentExpression):
            clocked.update(s.hierarchicalPath for s in _assigned_signals(node.left))
        return ast.VisitAction.Advance

    def visit(sym):
        if sym.kind == ast.SymbolKind.Subroutine:            # function/task locals are not signals
            return ast.VisitAction.Skip
        if sym.kind == ast.SymbolKind.GenerateBlock and sym.isUninstantiated:
            return ast.VisitAction.Skip
        if sym.kind == ast.SymbolKind.ProceduralBlock and _is_clocked(sym):
            sym.body.visit(collect_assignments)
            return ast.VisitAction.Advance
        if sym.kind not in (ast.SymbolKind.Variable, ast.SymbolKind.Net):
            return ast.VisitAction.Advance
        if sym.kind == ast.SymbolKind.Variable and sym.lifetime == ast.VariableLifetime.Automatic:
            return ast.VisitAction.Advance

        path = sym.hierarchicalPath
        assert path.startswith(prefix), path
        name = path[len(prefix):]
        t = sym.type.canonicalType
        if t.isIntegral:
            add_integral(name, t, path)
        elif (t.isUnpackedArray and t.hasFixedRange and t.fixedRange.lower == 0
              and t.arrayElementType.canonicalType.isIntegral):
            assert name not in seen, f"{name} listed twice"
            seen.add(name)
            file = sm.getFileName(sm.getFullyOriginalLoc(sym.location))
            memories.append((name, t.arrayElementType.canonicalType.bitWidth, t.fixedRange.width, file))
        else:
            notes.append(f"listed per element/field: {name} ({t})")
            per_leaf(name, t, path)
        return ast.VisitAction.Advance

    tops[0].visit(visit)
    registers = [(name, width) for name, width, path in variables if path in clocked]
    return memories, [(name, width) for name, width, _ in variables], registers, notes


@typechecked
def write_regs_mems(out_path: str, top: str, slang_args: list[str]) -> Path:
    """Writes regs_mems.dat to out_path (a folder to put regs_mems.dat in, or a file path)."""
    out = Path(out_path)
    if out.is_dir():
        out = out / "regs_mems.dat"
    memories, variables, registers, notes = regs_mems(top, slang_args)
    with open(out, "w") as f:
        for name, width, size, file in memories:
            f.write(f"Memories {name} {width} {size} {file}\n")
        for name, width in variables:
            f.write(f"Variables {name} {width}\n")
        for name, width in registers:
            f.write(f"Registers {name} {width}\n")
    for note in notes:
        print("sv_regs_mems: " + note, file=sys.stderr)
    return out