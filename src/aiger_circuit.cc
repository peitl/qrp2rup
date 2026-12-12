#include "aiger_circuit.hh"
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

// AIGER literals of qrp2rup variables and of intermediate nodes must fit the
// signed 32-bit records
static const int64_t MAX_RECORD_VAR = (INT32_MAX - 1) / 2;

AIGERCircuit::AIGERCircuit(const string& filename) :
	filename(filename), tmp_filename(filename + ".tmp"),
	tmp(tmp_filename, std::ios::binary | std::ios::trunc) {
	if (!tmp.good())
		fail("cannot write " + tmp_filename);
}

AIGERCircuit::~AIGERCircuit() {
	if (!finished)
		close_circuit();
}

void AIGERCircuit::fail(const string& message) {
	if (error.empty())
		error = message;
}

void AIGERCircuit::mark(vector<bool>& set, int32_t var) {
	if ((size_t) var >= set.size())
		set.resize(std::max((size_t) var + 1, 2 * set.size()), false);
	set[var] = true;
}

bool AIGERCircuit::member(const vector<bool>& set, int32_t var) {
	return (size_t) var < set.size() && set[var];
}

void AIGERCircuit::set_interface(const vector<int32_t>& inputs, const vector<int32_t>& outputs,
		int32_t formula_max_var) {
	this->inputs = inputs;
	this->outputs = outputs;
	this->formula_max_var = formula_max_var;
	for (int32_t v : inputs) mark(is_input, v);
	for (int32_t v : outputs) mark(is_output, v);
}

int32_t AIGERCircuit::lit(NewLit l) {
	if (l == CONST_TRUE) return 1;
	if (l == CONST_FALSE) return 0;
	int32_t var = std::abs(l);
	if (var > MAX_RECORD_VAR) {
		fail("variable " + std::to_string(var) + " is too large");
		return 0;
	}
	mark(used, var);
	return 2 * var + (l < 0);
}

int32_t AIGERCircuit::define(NewVar var) {
	if (var <= 0 || var > MAX_RECORD_VAR) {
		fail("cannot define variable " + std::to_string(var));
		return 0;
	}
	if (member(defined, var))
		fail("variable " + std::to_string(var) + " is defined twice");
	mark(defined, var);
	return 2 * var;
}

int32_t AIGERCircuit::new_node() {
	if (num_nodes >= MAX_RECORD_VAR) {
		fail("too many AND nodes");
		return 0;
	}
	++num_nodes;
	return -(int32_t) (2 * num_nodes);
}

void AIGERCircuit::record(int32_t lhs, int32_t rhs0, int32_t rhs1) {
	int32_t r[3] = {lhs, rhs0, rhs1};
	tmp.write(reinterpret_cast<const char*>(r), sizeof(r));
	++num_records;
}

// lhs := AND of rhs, as a balanced tree of 2-input ANDs
void AIGERCircuit::and_tree(int32_t lhs, vector<int32_t> rhs) {
	if (rhs.empty()) {
		record(lhs, 1, 1);
		return;
	}
	if (rhs.size() == 1) {
		record(lhs, rhs[0], 1);
		return;
	}
	while (rhs.size() > 2) {
		vector<int32_t> next;
		for (size_t i = 0; i + 1 < rhs.size(); i += 2) {
			int32_t n = new_node();
			record(n, rhs[i], rhs[i + 1]);
			next.push_back(n);
		}
		if (rhs.size() % 2 == 1)
			next.push_back(rhs.back());
		rhs.swap(next);
	}
	record(lhs, rhs[0], rhs[1]);
}

void AIGERCircuit::and_gate_lits(NewVar output, vector<int32_t> rhs) {
	and_tree(define(output), std::move(rhs));
}

// output = OR(rhs) = -AND(-rhs): the top AND is an intermediate node n and
// output := AND(-n, 1) (a buffer, as output can only be a positive AND)
void AIGERCircuit::or_gate_lits(NewVar output, vector<int32_t> rhs) {
	if (rhs.empty()) {
		record(define(output), 0, 0);
		return;
	}
	if (rhs.size() == 1) {
		record(define(output), rhs[0], 1);
		return;
	}
	for (int32_t& x : rhs)
		x = negate(x);
	int32_t n = new_node();
	and_tree(n, std::move(rhs));
	record(define(output), negate(n), 1);
}

void AIGERCircuit::or_gate(NewVar output, vector<NewLit>::const_iterator begin,
		vector<NewLit>::const_iterator end) {
	vector<int32_t> rhs;
	for (auto it = begin; it != end; ++it) rhs.push_back(lit(*it));
	or_gate_lits(output, std::move(rhs));
}

void AIGERCircuit::and_gate(NewVar output, vector<NewLit>::const_iterator begin,
		vector<NewLit>::const_iterator end) {
	vector<int32_t> rhs;
	for (auto it = begin; it != end; ++it) rhs.push_back(lit(*it));
	and_gate_lits(output, std::move(rhs));
}

void AIGERCircuit::or_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
		vector<NewLit>::const_reverse_iterator end) {
	vector<int32_t> rhs;
	for (auto it = begin; it != end; ++it) rhs.push_back(lit(*it));
	or_gate_lits(output, std::move(rhs));
}

void AIGERCircuit::and_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
		vector<NewLit>::const_reverse_iterator end) {
	vector<int32_t> rhs;
	for (auto it = begin; it != end; ++it) rhs.push_back(lit(*it));
	and_gate_lits(output, std::move(rhs));
}

void AIGERCircuit::or_gate(NewVar output, const vector<NewLit>& inputs) {
	or_gate(output, inputs.begin(), inputs.end());
}

void AIGERCircuit::and_gate(NewVar output, const vector<NewLit>& inputs) {
	and_gate(output, inputs.begin(), inputs.end());
}

// output = (input1 == input2) = -(input1 & -input2) & -(-input1 & input2)
void AIGERCircuit::equiv_gate(NewVar output, OldVar input1, NewVar input2) {
	int32_t a = lit(input1), b = lit(input2);
	int32_t n1 = new_node(), n2 = new_node();
	record(n1, a, negate(b));
	record(n2, negate(a), b);
	record(define(output), negate(n1), negate(n2));
}

// output = (query ? val_true : val_false)
//        = -(query & -val_true) & -(-query & -val_false)
void AIGERCircuit::ite_gate(NewVar output, OldLit query, NewLit val_false, NewLit val_true) {
	int32_t q = lit(query), f = lit(val_false), t = lit(val_true);
	int32_t n1 = new_node(), n2 = new_node();
	record(n1, q, negate(t));
	record(n2, negate(q), negate(f));
	record(define(output), negate(n1), negate(n2));
}

void AIGERCircuit::close_circuit() {
	finished = true;
	tmp.close();
	std::remove(tmp_filename.c_str());
}

void AIGERCircuit::close_circuit(NewVar max_var) {
	tmp.close();
	if (!tmp)
		fail("cannot write " + tmp_filename);
	for (int32_t v : inputs)
		if (member(defined, v))
			fail("input variable " + std::to_string(v) + " is defined by a gate");
	// a gate variable of a QCIR formula in the strategy: an extraction bug,
	// or a solver that places gate variables inside the prefix
	for (int32_t v = 1; v <= formula_max_var; ++v)
		if ((member(used, v) || member(defined, v)) && !member(is_input, v) && !member(is_output, v)) {
			fail("variable " + std::to_string(v) + " of the formula is neither an input nor an output (a gate variable?), but the strategy uses it");
			break;
		}
	if ((int64_t) max_var + num_nodes > MAX_RECORD_VAR)
		fail("too many variables");
	if (!error.empty()) {
		close_circuit();
		return;
	}

	// variables that are read or are outputs, but never defined: constant false
	vector<int32_t> constants;
	size_t n = std::max(used.size(), is_output.size());
	for (size_t v = 1; v < n; ++v)
		if ((member(used, v) || member(is_output, v)) && !member(defined, v) && !member(is_input, v))
			constants.push_back(v);

	std::ofstream out(filename);
	out << "aag " << ((int64_t) max_var + num_nodes) << " " << inputs.size() << " 0 "
		<< outputs.size() << " " << (num_records + constants.size()) << "\n";
	for (int32_t v : inputs)
		out << 2 * v << "\n";
	for (int32_t v : outputs)
		out << 2 * v << "\n";

	// copy the ANDs, numbering intermediate node k as max_var + k
	auto convert = [max_var](int32_t x) -> int64_t {
		if (x >= 0) return x;
		int64_t t = -(int64_t) x;
		return 2 * ((int64_t) max_var + (t >> 1)) + (t & 1);
	};
	std::ifstream in(tmp_filename, std::ios::binary);
	vector<int32_t> buffer(3 * 4096);
	uint64_t copied = 0;
	while (in) {
		in.read(reinterpret_cast<char*>(buffer.data()), buffer.size() * sizeof(int32_t));
		size_t got = in.gcount() / sizeof(int32_t);
		for (size_t i = 0; i + 2 < got; i += 3) {
			out << convert(buffer[i]) << " " << convert(buffer[i + 1]) << " " << convert(buffer[i + 2]) << "\n";
			++copied;
		}
	}
	in.close();
	for (int32_t v : constants)
		out << 2 * v << " 0 0\n";

	for (size_t i = 0; i < inputs.size(); ++i)
		out << "i" << i << " " << inputs[i] << "\n";
	for (size_t i = 0; i < outputs.size(); ++i)
		out << "o" << i << " " << outputs[i] << "\n";
	out << "c\nstrategy extracted by qrp2rup; inputs and outputs are named by their variable in the formula\n";
	out.close();

	finished = true;
	std::remove(tmp_filename.c_str());
	if (copied != num_records)
		fail("could not read back " + tmp_filename);
	else if (!out)
		fail("cannot write " + filename);
}
