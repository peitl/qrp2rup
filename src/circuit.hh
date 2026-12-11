#ifndef _CIRCUIT_H_
#define _CIRCUIT_H_

#include "types.hh"
#include <vector>

using std::vector;

class Circuit {
	public:
	virtual void or_gate(NewVar output, vector<NewLit>::const_iterator begin,
										vector<NewLit>::const_iterator end) = 0;
	virtual void and_gate(NewVar output, vector<NewLit>::const_iterator begin,
										vector<NewLit>::const_iterator end) = 0;
	virtual void or_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
										vector<NewLit>::const_reverse_iterator end) = 0;
	virtual void and_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
										vector<NewLit>::const_reverse_iterator end) = 0;
	virtual void or_gate(NewVar output, const vector<NewLit>& inputs) = 0;
	virtual void and_gate(NewVar output, const vector<NewLit>& inputs) = 0;

	// virtual void or_gate(NewVar output, vector<OldLit>::const_iterator begin,
	// 									vector<OldLit>::const_iterator end) = 0;
	// virtual void and_gate(NewVar output, vector<OldLit>::const_iterator begin,
	// 									vector<OldLit>::const_iterator end) = 0;
	// virtual void or_gate(NewVar output, vector<OldLit>::const_reverse_iterator begin,
	// 									vector<OldLit>::const_reverse_iterator end) = 0;
	// virtual void and_gate(NewVar output, vector<OldLit>::const_reverse_iterator begin,
	// 									vector<OldLit>::const_reverse_iterator end) = 0;
	// virtual void or_gate(NewVar output, const vector<OldLit>& inputs) = 0;
	// virtual void and_gate(NewVar output, const vector<OldLit>& inputs) = 0;

	virtual void equiv_gate(NewVar output, OldVar input1, NewVar input2) = 0;
	// output = (query ? val_true : val_false); a value may be CONST_TRUE or
	// CONST_FALSE
	virtual void ite_gate(NewVar output, OldLit query, NewLit val_false, NewLit val_true) = 0;

	NewVar CONST_TRUE = 0, CONST_FALSE = 0; // set by the ProofTranslator
	ClauseCNT num_clauses = 0;
	ClauseCNT num_gates = 0;
	virtual void close_circuit() = 0;
	virtual void close_circuit(NewVar) = 0;
};

#endif
