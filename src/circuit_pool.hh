#ifndef _CIRCUIT_POOL_H_
#define _CIRCUIT_POOL_H_

#include "circuit.hh"
#include <vector>

using std::vector;

/* A circuit that passes every call on to each of its members, so that the
 * same strategy is written to several outputs at once (the CNF certificate,
 * and with -a the AIGER file). The pool does not own its members. Counts
 * such as CNFCircuit::num_clauses belong to the members: the pool has none. */
class CircuitPool : public Circuit {
	vector<Circuit*> members;

	public:
	void add(Circuit& circuit) {
		circuit.set_constants(CONST_TRUE, CONST_FALSE);
		members.push_back(&circuit);
	}

	void set_constants(NewVar const_true, NewVar const_false) override {
		Circuit::set_constants(const_true, const_false);
		for (Circuit* c : members) c->set_constants(const_true, const_false);
	}

	void or_gate(NewVar output, vector<NewLit>::const_iterator begin,
			vector<NewLit>::const_iterator end) override {
		for (Circuit* c : members) c->or_gate(output, begin, end);
	}
	void and_gate(NewVar output, vector<NewLit>::const_iterator begin,
			vector<NewLit>::const_iterator end) override {
		for (Circuit* c : members) c->and_gate(output, begin, end);
	}
	void or_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
			vector<NewLit>::const_reverse_iterator end) override {
		for (Circuit* c : members) c->or_gate(output, begin, end);
	}
	void and_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
			vector<NewLit>::const_reverse_iterator end) override {
		for (Circuit* c : members) c->and_gate(output, begin, end);
	}
	void or_gate(NewVar output, const vector<NewLit>& inputs) override {
		for (Circuit* c : members) c->or_gate(output, inputs);
	}
	void and_gate(NewVar output, const vector<NewLit>& inputs) override {
		for (Circuit* c : members) c->and_gate(output, inputs);
	}
	void equiv_gate(NewVar output, OldVar input1, NewVar input2) override {
		for (Circuit* c : members) c->equiv_gate(output, input1, input2);
	}
	void ite_gate(NewVar output, OldLit query, NewLit val_false, NewLit val_true) override {
		for (Circuit* c : members) c->ite_gate(output, query, val_false, val_true);
	}

	void close_circuit() override {
		for (Circuit* c : members) c->close_circuit();
	}
	void close_circuit(NewVar max_var) override {
		for (Circuit* c : members) c->close_circuit(max_var);
	}
};

#endif
