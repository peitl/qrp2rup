#ifndef _AIGER_CIRCUIT_H_
#define _AIGER_CIRCUIT_H_

#include "circuit.hh"
#include <cstdint>
#include <fstream>
#include <string>
#include <vector>

using std::vector;
using std::string;

/* The strategy as an and-inverter graph in ASCII AIGER (aag), streamed.
 *
 * A qrp2rup variable v is AIGER variable v (literal 2v), so inputs and outputs
 * keep their numbers from the formula. A gate becomes 2-input ANDs; the extra
 * AND nodes it needs (intermediate nodes) are numbered by a counter of their
 * own, because qrp2rup keeps allocating variables while it translates.
 * Every AND is appended to <file>.tmp as a record of three signed 32-bit
 * numbers: a number >= 0 is the AIGER literal of a qrp2rup variable (or the
 * constant 0/1), a negative number -(2k+s) is intermediate node k with sign s.
 * close_circuit(max_var) reads the ANDs back into memory (about 20 bytes per
 * AND: the record and an index of the defining records) and writes those in
 * the cone of the outputs: the translator also writes gates that only its
 * RUP proof needs. Intermediate node k becomes AIGER variable
 * max_var + k, and every variable in the cone that is not an input and never
 * defined becomes the constant false: the last link of each strategy chain,
 * which the RUP proof leaves open, and outputs never reduced.
 *
 * An output (a variable of the strategy's player) can be given a definition
 * from the matrix after the translation (define_output). Its records come
 * after all others and win over the head of the output's decision list,
 * which the output then no longer reads, so the list leaves the cone.
 *
 * An OR gate's top node is a negated AND, and an AIGER variable can only be
 * defined as a positive AND, so v = OR(...) gets a buffer v = AND(-n, 1).
 * Apart from dropping what the outputs do not read, the file is not
 * simplified: any AIG tool can do that. */
class AIGERCircuit : public Circuit {
	public:
	// set on the first error (the file is then not written)
	string error;

	AIGERCircuit(const string& filename);
	~AIGERCircuit();

	// the formula's variables for the AIGER interface, in the order to write:
	// inputs are the opponent's variables, outputs the strategy's variables.
	// formula_max_var is the formula's largest variable: a variable up to it
	// that is neither an input nor an output (a QCIR gate variable) must not
	// occur in the strategy, which would then depend on it (close fails),
	// unless it is internal: a gate defined in the trace, which the strategy
	// defines itself
	void set_interface(const vector<int32_t>& inputs, const vector<int32_t>& outputs,
			int32_t formula_max_var, const vector<int32_t>& internal);

	void or_gate(NewVar output, vector<NewLit>::const_iterator begin,
			vector<NewLit>::const_iterator end) override;
	void and_gate(NewVar output, vector<NewLit>::const_iterator begin,
			vector<NewLit>::const_iterator end) override;
	void or_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
			vector<NewLit>::const_reverse_iterator end) override;
	void and_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
			vector<NewLit>::const_reverse_iterator end) override;
	void or_gate(NewVar output, const vector<NewLit>& inputs) override;
	void and_gate(NewVar output, const vector<NewLit>& inputs) override;
	void equiv_gate(NewVar output, OldVar input1, NewVar input2) override;
	void ite_gate(NewVar output, OldLit query, NewLit val_false, NewLit val_true) override;

	// output := f if positive, -f otherwise, where f = OR_j AND(terms[j]):
	// a definition from the matrix that replaces the output's decision list
	// (see ProofTranslator::choose_aiger_outputs); at most once per
	// output, and after all gates of the translation
	void define_output(NewVar output, bool positive, const vector<vector<OldLit>>& terms);

	// after a failure: write nothing, remove the temporary file
	void close_circuit() override;
	// write the AIGER file
	void close_circuit(NewVar max_var) override;

	private:
	const string filename, tmp_filename;
	std::ofstream tmp;
	bool finished = false;
	uint32_t num_nodes = 0;   // intermediate nodes
	uint64_t num_records = 0; // ANDs in the temporary file
	vector<bool> defined, used, is_input, is_output, is_internal;
	// outputs given a definition by define_output
	vector<bool> has_definition;
	// the first record written by define_output (UINT64_MAX if none)
	uint64_t first_definition_record = UINT64_MAX;
	vector<int32_t> inputs, outputs;
	int32_t formula_max_var = 0;

	void fail(const string& message);
	static void mark(vector<bool>& set, int32_t var);
	static bool member(const vector<bool>& set, int32_t var);
	// record numbers (see above)
	int32_t lit(NewLit l);
	int32_t define(NewVar var);
	int32_t new_node();
	static int32_t negate(int32_t x) { return x >= 0 ? x ^ 1 : -((-x) ^ 1); }
	void record(int32_t lhs, int32_t rhs0, int32_t rhs1);
	void and_tree(int32_t lhs, vector<int32_t> rhs);
	void or_gate_lits(NewVar output, vector<int32_t> rhs);
	void and_gate_lits(NewVar output, vector<int32_t> rhs);
};

#endif
