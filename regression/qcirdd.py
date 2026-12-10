#!/usr/bin/env python3
"""
Greedy minimizer for failing cleansed prenex QCIR formulas (the QCIR
counterpart of qbfdd.py, much simpler).

Usage: qcirdd.py INFILE OUTFILE CMD [ARG...]

CMD ARG... FILE is run on candidate formulas; a candidate is kept if the
command exits with the same code as on INFILE (which must be nonzero).
Reductions, repeated until none applies:
  - drop one input of an AND/OR gate (at least one input stays)
  - replace a gate by one of its inputs everywhere (not the output gate)
  - remove gates the output does not depend on, and variables that no gate
    uses, and empty quantifier blocks (adjacent blocks of the same type are
    merged)
Other gate types (XOR, ITE) are kept as they are. The result is written to
OUTFILE after every successful reduction.
"""

import re
import subprocess
import sys
import tempfile
import os

TIMEOUT = 120  # seconds per test run


def parse(path):
    blocks = []      # [quantifier, [vars]]
    output = None
    gates = []       # [name, op, [literals as strings]]
    with open(path) as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            m = re.match(r"(forall|exists|free)\s*\((.*)\)$", line, re.I)
            if m:
                vs = [v.strip() for v in m.group(2).split(",") if v.strip()]
                blocks.append([m.group(1).lower(), vs])
                continue
            m = re.match(r"output\s*\((.*)\)$", line, re.I)
            if m:
                output = m.group(1).strip()
                continue
            m = re.match(r"(\S+)\s*=\s*(\w+)\s*\((.*)\)$", line)
            if m:
                ins = [x.strip() for x in m.group(3).split(",") if x.strip()]
                gates.append([m.group(1), m.group(2).lower(), ins])
                continue
            raise ValueError("cannot parse line: " + line)
    return blocks, output, gates


def write(path, formula):
    blocks, output, gates = formula
    with open(path, "w") as f:
        f.write("#QCIR-G14\n")
        for q, vs in blocks:
            f.write("{}({})\n".format(q, ", ".join(vs)))
        f.write("output({})\n".format(output))
        for name, op, ins in gates:
            f.write("{} = {}({})\n".format(name, op, ", ".join(ins)))


def var(lit):
    return lit[1:] if lit.startswith("-") else lit


def neg(lit):
    return lit[1:] if lit.startswith("-") else "-" + lit


def clean(formula):
    """Remove unreachable gates, unused variables, empty blocks."""
    blocks, output, gates = formula
    by_name = {g[0]: g for g in gates}
    reachable = set()
    stack = [var(output)]
    while stack:
        v = stack.pop()
        if v in reachable:
            continue
        reachable.add(v)
        if v in by_name:
            stack.extend(var(l) for l in by_name[v][2])
    gates = [g for g in gates if g[0] in reachable]
    used = set()
    for g in gates:
        used.update(var(l) for l in g[2])
    used.add(var(output))
    new_blocks = []
    for q, vs in blocks:
        vs = [v for v in vs if v in used]
        if not vs:
            continue
        if new_blocks and new_blocks[-1][0] == q:
            new_blocks[-1][1].extend(vs)
        else:
            new_blocks.append([q, vs])
    return new_blocks, output, gates


def copy(formula):
    blocks, output, gates = formula
    return ([[q, list(vs)] for q, vs in blocks], output,
            [[n, op, list(ins)] for n, op, ins in gates])


def candidates(formula):
    """Yield reduced formulas, smallest changes last is not important."""
    blocks, output, gates = formula
    # replace a gate by one of its inputs
    for gi, (name, op, ins) in enumerate(gates):
        if name == var(output) or op not in ("and", "or"):
            continue
        for lit in ins:
            new = copy(formula)
            for g in new[2]:
                g[2] = [(lit if l == name else neg(lit) if l == "-" + name else l)
                        for l in g[2]]
            yield clean(new)
    # drop one input of a gate
    for gi, (name, op, ins) in enumerate(gates):
        if op not in ("and", "or") or len(ins) <= 1:
            continue
        for li in range(len(ins)):
            new = copy(formula)
            del new[2][gi][2][li]
            yield clean(new)


def size(formula):
    return sum(len(g[2]) + 1 for g in formula[2])


def run(cmd, formula, tmpdir):
    path = os.path.join(tmpdir, "candidate.qcir")
    write(path, formula)
    try:
        return subprocess.run(cmd + [path], stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL, timeout=TIMEOUT).returncode
    except subprocess.TimeoutExpired:
        return None


def main():
    if len(sys.argv) < 4:
        print(__doc__)
        sys.exit(2)
    infile, outfile, cmd = sys.argv[1], sys.argv[2], sys.argv[3:]
    formula = clean(parse(infile))
    with tempfile.TemporaryDirectory() as tmpdir:
        target = run(cmd, formula, tmpdir)
        if not target:
            print("the command does not fail on the input (exit code {})".format(target))
            sys.exit(1)
        print("failing exit code: {}, size {}".format(target, size(formula)))
        write(outfile, formula)
        tests = 0
        progress = True
        while progress:
            progress = False
            for cand in candidates(formula):
                if size(cand) >= size(formula):
                    continue
                tests += 1
                if run(cmd, cand, tmpdir) == target:
                    formula = cand
                    write(outfile, formula)
                    print("size {} ({} tests)".format(size(formula), tests), flush=True)
                    progress = True
                    break
        print("done: size {}, {} tests".format(size(formula), tests))


if __name__ == "__main__":
    main()
