# qrp2rup

QRP2RUP is a proof checker and strategy extractor for long-distance Q-resolution proofs of both true and false quantified Boolean formulas.
It implements the algorithm described by Balabanov, Janota, Jiang, and Widl in their [AAAI'15 paper](https://ojs.aaai.org/index.php/AAAI/article/view/9750).
The program works with proofs in the [QRP](https://fmv.jku.at/qbfcert/qrp.format) format, as well as in a compact QRP-style format emitted by the QBF solver [Qute](https://github.com/fslivovsky/qute).

A distinctive feature of QRP2RUP is the ability to produce DRUP proofs certifying validity of the extracted strategies for the original formula, as described in [our SAT'18 paper](https://link.springer.com/chapter/10.1007/978-3-319-94144-8_16).

Compared to what is described in the SAT'18 paper, QRP2RUP can now also automatically produce a GRAT elaborated version of the DRUP proof of strategy soundness, checkable by the formally verified checker `gratchk` from the [GRAT package](https://www21.in.tum.de/~lammich/grat/).
In the course of the GRAT implementation, I discovered that the originally extracted DRUP proof was not optimal and improved the propagation properties (which are captured explicitly in the GRAT proof hint).
This development and the GRAT capability are not described in any published paper at the moment of writing (late 2025).

## Requirements

[CMake](https://cmake.org/) version >= 3.10 and a C++-14 compiler.

## Install

Run the usual CMake sequence. 

```bash
cmake -Bbuild
cmake --build build
```

The default build type is `Release` (optimized, without assertions); for a build with assertions and debug information pass `-DCMAKE_BUILD_TYPE=Debug` to the first command.

## Usage

Check a proof with `./qrp2rup <qrpfile>`.
Optionally specify a QDIMACS file with `./qrp2rup <qrpfile> <qdimacs>`.
`qrp2rup` checks the correctness of the proof and automatically extracts a winning strategy in CNF format to `<qrpfile>.cert`, combines it with the original QDIMACS if given into `<qrpfile>.cnf`, writes a DRUP proof of unsatisfiability of the combined file (strategy plugged into the original QDIMACS formula) into `<qrpfile>.rup`, and writes GRAT annotations that allow checking with `gratchk` into `<qrpfile>.grat`.

See `./qrp2rup --help` for all options.

### QCIR

For a trace of a QCIR formula (from Qute), give the QCIR file as the formula: `./qrp2rup <qrpfile> <qcirfile>` (it is recognized by its first line, which starts with `#`).
Of the QCIR file only the variable numbers and the prefix are used for now: the fresh variables of the strategy are numbered above all its variables, so that they do not collide with gate variables, and the prefix of the trace must declare exactly the file's prefix variables, with the same quantifiers. The axioms of the trace are not checked against the gates, and the combined CNF contains the axioms of the trace instead of the formula.
Variable names must be integers.
Without the formula file, a fresh variable can get the number of a gate that the trace does not mention, and the strategy then contradicts that gate's definition.
`regression/qcir2cnf.py` writes the Tseitin encoding of a QCIR file's gates, for example to check that the strategy CNF is consistent with it.

### Gates defined in the trace (Qute's CEGAR model generation)

Traces of `qute --model-generation cegar` (QDIMACS only) introduce the CEGAR selectors as gates defined during the proof, with two more kinds of line:

- `x <var> <or|and> <lit> ... <lit> 0` defines the fresh variable `var` as the OR (or AND) of the literals, which are variables of the formula or earlier gates. The gate sits right after the innermost quantifier block that contains one of its inputs (through gates too) and before the next block. It is existential in clauses and universal in terms, as in the QLRUP format.
- `o <id> 1 <gate> <lit> ... <lit> 0` is a term without premises that follows from one Tseitin clause of the gate: the negations of its literals contain all literals of that clause. For `g = OR(l_1, ..., l_k)` the clauses are `(g, -l_i)` and `(-g, l_1, ..., l_k)`; for AND they are `(-g, l_i)` and `(g, -l_1, ..., -l_k)`.

An initial term may cover a clause `C` of the matrix through a positive OR gate `s = OR(L)` with `L` contained in `C` instead of sharing a literal with `C`.
`qrp2rup` checks that every gate variable is fresh (not a variable of the formula, in no earlier line of the trace) and that its inputs are variables of the formula or earlier gates.
It writes each gate into the certificate, where the strategy may read it, and into the AIGER strategy as an internal node; the RUP proof derives the `o` terms and the clauses covered through gates from the gate's clauses.
Such traces need the formula file.
Gates in clauses (`o` lines of type `0`, gates in input clauses) are not supported yet: they would need the definitions in the QRAT proof.

### Strategy as an AIGER circuit

With `-a` (`--aig-strategy`), `qrp2rup` additionally writes the strategy as an and-inverter graph in the ASCII [AIGER](https://fmv.jku.at/aiger/) format to `<qrpfile>.aag`.
This needs the formula file, QDIMACS or QCIR.

- The strategy is for the winning player: for a false formula, the outputs are the universal variables and the inputs the existential ones; for a true formula, the other way round. Variables that occur in the matrix but not in the prefix (free variables) count as outermost existentials, and so do the `free(...)` variables of a QCIR formula.
- For QCIR, the inputs and outputs are the prefix variables only: the strategy never depends on gate variables, because Qute places them after all prefix variables (`qrp2rup` fails if one occurs in the strategy, and also if the prefix of the trace differs from the QCIR file's).
- Gates defined in the trace (`x` lines) are neither inputs nor outputs: the AIG defines them from their inputs, like its other internal nodes.
- Inputs and outputs keep their numbers from the formula: variable `v` is AIGER literal `2v`, and the symbol table names each input and output by its variable number. They are listed by quantifier level, then by number. Each output depends only on inputs quantified to its left.
- The strategy of a variable is a decision list with one entry per reduction of it in the proof. For each output the AIG writes the smallest of three, counted as written: the constant false, if the decision list only ever sets the variable false (that list computes the constant anyway); for a true QDIMACS formula, a definition from the matrix; or the decision list. The definition of an existential variable `v` comes from the clauses that contain one of its literals `p`: `p := OR_j AND(-R_j)` over the clauses `(p | R_j)`, the least value they allow; for the Tseitin variables of a circuit encoding it is the gate, where the decision list has one entry per initial term. These definitions are acyclic and read only variables quantified no deeper than `v`; a variable gets one only if no decision list that stays in the strategy reads it (the later decision lists are functions of `v` that win only for the values it has in the strategy they come from). Then they keep the strategy winning (see `ProofTranslator::choose_aiger_outputs`). `--aig-no-definitions` writes every decision list. The CNF certificate and the proofs always contain the decision lists, so with definitions the AIG is a different (also winning) strategy from the one in `<qrpfile>.cert`.
- The circuit has no latches and is not simplified beyond leaving out the gates that no output reads (the rest are translated one by one, values the proof leaves open become constant false); run an AIG tool such as [ABC](https://github.com/berkeley-abc/abc) to simplify it.
- The other outputs are the same with and without `-a`.

`regression/aagcheck.py` checks such a file against the formula (QDIMACS or QCIR) and writes a CNF that is unsatisfiable if and only if the strategy wins.

## Limitations and Roadmap

At the moment `qrp2rup`

- reads only the variable numbers and the prefix of a QCIR formula file: the axioms of the trace are not checked against its gates
- does not support named (non-integer) variables
- does not support gates defined in the trace that occur in clauses (Qute's CEGAR selectors occur only in terms)
- has limited capabilities for core extraction
- has limited support for enumeration proofs (should be able to handle proofs emitted by `qute --enumerate`, but support is experimental)

## Troubleshooting

Reach out to me at `peitl@ac.tuwien.ac.at`.
