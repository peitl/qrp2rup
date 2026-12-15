#!/usr/bin/env python3
"""Writes the Tseitin encoding of the gates of a QCIR file as CNF.

Usage: qcir2cnf.py FORMULA.qcir OUT.cnf [CNF ...]

Every gate g = and/or/xor/ite(...) becomes the clauses of g <-> its
definition, with the variable numbers of the file (only integer names are
supported). The output unit is not added. The clauses of the given CNF
files are appended, so that, e.g., a strategy CNF written by qrp2rup can be
checked for consistency with the circuit: the gate definitions alone are
always satisfiable, so a conjunction that is not satisfiable means the
other clauses contradict the circuit.
"""
import re
import sys


def parse_gates(path):
    gates = []
    with open(path) as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith('#') or '=' not in line:
                continue
            m = re.match(r'(\S+)\s*=\s*(\w+)\s*\((.*)\)$', line)
            if not m:
                sys.exit('qcir2cnf.py: cannot parse the gate line: ' + line)
            try:
                g = int(m.group(1))
                inputs = [int(x) for x in m.group(3).split(',') if x.strip()]
            except ValueError:
                sys.exit('qcir2cnf.py: only integer variable names are supported: ' + line)
            gates.append((g, m.group(2).lower(), inputs))
    return gates


def tseitin(g, op, inputs):
    if op == 'and':
        return [[-g, x] for x in inputs] + [[g] + [-x for x in inputs]]
    if op == 'or':
        return [[g, -x] for x in inputs] + [[-g] + inputs]
    if op == 'xor':
        a, b = inputs
        return [[-g, a, b], [-g, -a, -b], [g, -a, b], [g, a, -b]]
    if op == 'ite':
        c, t, e = inputs
        return [[-g, -c, t], [-g, c, e], [g, -c, -t], [g, c, -e]]
    sys.exit('qcir2cnf.py: unknown gate type ' + op)


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    clauses = []
    for g, op, inputs in parse_gates(sys.argv[1]):
        clauses += tseitin(g, op, inputs)
    for path in sys.argv[3:]:
        with open(path) as f:
            for line in f:
                tokens = line.split()
                if tokens and not tokens[0].startswith('c') and tokens[0] != 'p':
                    clauses.append([int(x) for x in tokens if x != '0'])
    num_vars = max([abs(l) for c in clauses for l in c] + [0])
    with open(sys.argv[2], 'w') as f:
        f.write('p cnf %d %d\n' % (num_vars, len(clauses)))
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')


if __name__ == '__main__':
    main()
