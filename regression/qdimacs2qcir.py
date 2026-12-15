#!/usr/bin/env python3
"""
Convert a QDIMACS formula into cleansed prenex QCIR: one OR gate per clause
and an AND gate over them as the output. Used to fuzz Qute's QCIR input path
with formulas of both truth values and many quantifier blocks.

Usage: qdimacs2qcir.py IN.qdimacs OUT.qcir
"""

import sys


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    blocks, clauses, num_vars = [], [], 0
    with open(sys.argv[1]) as f:
        tokens = []
        for line in f:
            parts = line.split()
            # a comment line starts with c, possibly more c's
            if not parts or parts[0].startswith("c"):
                continue
            if parts[0] == "p":
                num_vars = int(parts[2])
            elif parts[0] in ("a", "e"):
                vs = [v for v in parts[1:] if v != "0"]
                if vs:
                    blocks.append(("forall" if parts[0] == "a" else "exists", vs))
            else:
                tokens.extend(parts)
        clause = []
        for t in tokens:
            if t == "0":
                clauses.append(clause)
                clause = []
            else:
                clause.append(t)
    # QCIR gate variables must not clash with the formula's variables
    quantified = {int(v) for _, vs in blocks for v in vs}
    used = {abs(int(l)) for c in clauses for l in c}
    next_gate = max([num_vars] + list(quantified) + list(used)) + 1
    out = next_gate + len(clauses)
    # free variables (in clauses but not quantified) are existential, outermost
    free = [str(v) for v in sorted(used - quantified)]
    if free:
        if blocks and blocks[0][0] == "exists":
            blocks[0] = ("exists", free + blocks[0][1])
        else:
            blocks.insert(0, ("exists", free))
    with open(sys.argv[2], "w") as f:
        f.write("#QCIR-G14\n")
        for q, vs in blocks:
            f.write("{}({})\n".format(q, ", ".join(vs)))
        f.write("output({})\n".format(out))
        gates = []
        for i, c in enumerate(clauses):
            g = next_gate + i
            gates.append(str(g))
            f.write("{} = or({})\n".format(g, ", ".join(c)))
        f.write("{} = and({})\n".format(out, ", ".join(gates)))


if __name__ == "__main__":
    main()
