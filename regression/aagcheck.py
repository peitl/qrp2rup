#!/usr/bin/env python3
"""Checks an AIGER strategy written by qrp2rup -a.

Usage: aagcheck.py FORMULA STRATEGY.aag true|false CNF_OUT

FORMULA is QDIMACS, or QCIR if it ends in .qcir.

Static checks (exit code 1 and a message if one fails):
  - the header is "aag M I 0 O A" and M covers every variable;
  - the outputs are exactly the variables of the strategy's player (universal
    if the formula is false, existential if it is true), unnegated, and the
    inputs exactly the other player's; free variables (in the matrix but not
    in the prefix) count as outermost existentials, and so do the free(...)
    variables of a QCIR formula; QCIR gate variables are neither, and must not
    occur in the AIG;
  - every AND is defined once, no input is defined, every literal read and
    every output is defined (an AND or an input), and there is no cycle;
  - no output depends on an input at its own or a deeper quantifier level.

Writes CNF_OUT, which is unsatisfiable iff the strategy wins: the ANDs as
clauses (AIGER variable v is CNF variable v, so inputs and outputs are the
formula's variables), conjoined with the matrix if the formula is false, or
with the negated matrix if it is true. For QCIR the matrix is the Tseitin
encoding of the gates (qcir2cnf.py) with the output unit, or with the negated
output unit. The caller runs a SAT solver on it.
"""
import re
import sys

import qcir2cnf


def parse_qdimacs(path):
    depth, existential, matrix = {}, {}, []
    level, last = 0, None
    with open(path) as f:
        for line in f:
            tokens = line.split()
            # a comment line starts with c, possibly more c's (QBFLIB lut4_3_fAND)
            if not tokens or tokens[0].startswith('c') or tokens[0] == 'p':
                continue
            if tokens[0] in ('a', 'e'):
                if tokens[0] != last:
                    level, last = level + 1, tokens[0]
                for x in tokens[1:-1]:
                    depth[int(x)] = level
                    existential[int(x)] = tokens[0] == 'e'
            else:
                matrix.append([int(x) for x in tokens if x != '0'])
    for clause in matrix:
        for lit in clause:
            if abs(lit) not in depth:
                depth[abs(lit)] = 0
                existential[abs(lit)] = True
    return depth, existential, matrix


def parse_qcir(path):
    """Prefix (as parse_qdimacs, free variables at depth 0), the Tseitin
    clauses of the gates, the gate variables, and the output literal."""
    depth, existential = {}, {}
    level, last, output = 0, None, None
    with open(path) as f:
        for raw in f:
            line = raw.strip()
            m = re.match(r'(exists|forall|free)\s*\((.*)\)$', line, re.I)
            if m:
                q = m.group(1).lower()
                if q == 'free':
                    d = 0
                else:
                    if q != last:
                        level, last = level + 1, q
                    d = level
                for x in m.group(2).split(','):
                    if x.strip():
                        depth[int(x)] = d
                        existential[int(x)] = q != 'forall'
                continue
            m = re.match(r'output\s*\((.*)\)$', line, re.I)
            if m:
                output = int(m.group(1))
    gates = qcir2cnf.parse_gates(path)
    clauses = [c for g, op, inputs in gates for c in qcir2cnf.tseitin(g, op, inputs)]
    return depth, existential, clauses, {g for g, _, _ in gates}, output


def check(formula, aag, value):
    qcir = formula.endswith('.qcir')
    if qcir:
        depth, existential, tseitin, gate_vars, output = parse_qcir(formula)
        matrix = []
    else:
        depth, existential, matrix = parse_qdimacs(formula)
        gate_vars = set()
    with open(aag) as f:
        lines = f.read().split('\n')
    header = lines[0].split()
    if len(header) != 6 or header[0] != 'aag' or header[3] != '0':
        return ['bad header: ' + lines[0]], None
    M, I, _, O, A = map(int, header[1:])
    inputs = [int(x) for x in lines[1:1 + I]]
    outputs = [int(x) for x in lines[1 + I:1 + I + O]]
    ands = [tuple(map(int, l.split())) for l in lines[1 + I + O:1 + I + O + A]]
    errors = []

    strategy_existential = value == 'true'
    want_outputs = sorted(v for v in depth if existential[v] == strategy_existential)
    want_inputs = sorted(v for v in depth if existential[v] != strategy_existential)
    if any(x % 2 for x in inputs + outputs):
        errors.append('negated input or output literal')
    if sorted(x // 2 for x in outputs) != want_outputs:
        errors.append('outputs are not the %s variables' % ('existential' if strategy_existential else 'universal'))
    if sorted(x // 2 for x in inputs) != want_inputs:
        errors.append('inputs are not the opponent\'s variables')

    input_vars = set(x // 2 for x in inputs)
    gate = {}
    for lhs, a, b in ands:
        if lhs % 2 or lhs < 2:
            errors.append('AND with lhs %d' % lhs)
        elif lhs // 2 in input_vars:
            errors.append('input %d defined by an AND' % (lhs // 2))
        elif lhs // 2 in gate:
            errors.append('variable %d defined twice' % (lhs // 2))
        gate[lhs // 2] = (a, b)
    defined = lambda x: x < 2 or x // 2 in gate or x // 2 in input_vars
    for lhs, a, b in ands:
        for x in (a, b):
            if not defined(x):
                errors.append('literal %d read but not defined' % x)
    for x in outputs:
        if not defined(x):
            errors.append('output %d not defined' % x)
    all_vars = [x // 2 for t in ands for x in t] + [x // 2 for x in inputs + outputs]
    if all_vars and M < max(all_vars):
        errors.append('M = %d is smaller than variable %d' % (M, max(all_vars)))
    in_aig_gates = sorted(gate_vars.intersection(all_vars))
    if in_aig_gates:
        errors.append('QCIR gate variables in the AIG: %s' % ' '.join(map(str, in_aig_gates[:5])))
    if errors:
        return errors, None

    # deepest input every node depends on, as (depth, input) or None for a
    # node that reads no input, by iterative depth-first search. That is all
    # the dependency check needs; a bit set of inputs per node took memory
    # quadratic in the variable numbers (MemoryError at 15 GB in the QBFLIB
    # run, fpu-01Xh-error02-nonuniform-depth-26).
    support = {v: (depth[v], v) for v in input_vars}
    ON_STACK = object()
    for root in gate:
        if root in support:
            continue
        stack = [(root, False)]
        while stack:
            v, expanded = stack.pop()
            if expanded:
                s = None
                for x in gate[v]:
                    if x >= 2 and support[x // 2] is not None:
                        s = support[x // 2] if s is None else max(s, support[x // 2])
                support[v] = s
                continue
            if v in support:
                if support[v] is ON_STACK:
                    return ['cycle through variable %d' % v], None
                continue
            support[v] = ON_STACK
            stack.append((v, True))
            for x in gate[v]:
                if x >= 2:
                    w = x // 2
                    if support.get(w) is ON_STACK:
                        return ['cycle through variable %d' % w], None
                    if w not in support:
                        stack.append((w, False))
    for x in outputs:
        v = x // 2
        s = support[v] if v in gate else None
        if s is not None and s[0] >= depth[v]:
            errors.append('output %d depends on an input at its level or deeper: %d'
                          % (v, s[1]))

    # the CNF: constant literals via a variable forced true
    true_var = M + 1
    def cnf_lit(x):
        if x < 2:
            return true_var if x == 1 else -true_var
        return -(x // 2) if x % 2 else x // 2
    clauses = [[true_var]]
    for lhs, a, b in ands:
        o = lhs // 2
        clauses += [[-o, cnf_lit(a)], [-o, cnf_lit(b)], [o, -cnf_lit(a), -cnf_lit(b)]]
    num_vars = true_var
    if qcir:
        # the gate variables do not occur in the AIG (checked above), and the
        # AIG's own nodes are numbered above the formula's variables
        clauses += tseitin + [[output if value == 'false' else -output]]
    elif value == 'false':
        clauses += matrix
    else:
        # some clause is falsified: s_i -> (every literal of clause i false)
        selectors = []
        for clause in matrix:
            num_vars += 1
            selectors.append(num_vars)
            clauses += [[-num_vars, -lit] for lit in clause]
        clauses.append(selectors)
    num_vars = max([num_vars] + [abs(l) for c in clauses for l in c])
    return errors, (num_vars, clauses)


def main():
    if len(sys.argv) != 5 or sys.argv[3] not in ('true', 'false'):
        sys.exit(__doc__)
    formula, aag, value, cnf_out = sys.argv[1:]
    errors, cnf = check(formula, aag, value)
    if cnf:
        num_vars, clauses = cnf
        with open(cnf_out, 'w') as f:
            f.write('p cnf %d %d\n' % (num_vars, len(clauses)))
            for clause in clauses:
                f.write(' '.join(map(str, clause)) + ' 0\n')
    if errors:
        print('\n'.join(errors[:10]))
        sys.exit(1)


if __name__ == '__main__':
    main()
