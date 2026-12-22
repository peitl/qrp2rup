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
		int32_t formula_max_var, const vector<int32_t>& internal) {
	this->inputs = inputs;
	this->outputs = outputs;
	this->formula_max_var = formula_max_var;
	for (int32_t v : inputs) mark(is_input, v);
	for (int32_t v : outputs) mark(is_output, v);
	for (int32_t v : internal) mark(is_internal, v);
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
	if (first_definition_record != UINT64_MAX)
		fail("variable " + std::to_string(var) + " is defined after a definition from the matrix");
	return 2 * var;
}

void AIGERCircuit::define_output(NewVar output, bool positive, const vector<vector<OldLit>>& terms) {
	if (!member(is_output, output) || member(has_definition, output)) {
		fail("cannot give variable " + std::to_string(output) + " a definition");
		return;
	}
	mark(has_definition, output);
	if (first_definition_record == UINT64_MAX)
		first_definition_record = num_records;
	if (terms.empty()) {
		// f = OR() = false: the constant
		int32_t c = positive ? 0 : 1;
		record(2 * output, c, c);
		return;
	}
	// the negations of the terms' ANDs: -f = AND of them
	vector<int32_t> neg_terms;
	for (const vector<OldLit>& term : terms) {
		vector<int32_t> rhs;
		for (OldLit l : term)
			rhs.push_back(lit(l));
		int32_t a;
		if (rhs.empty()) {
			a = 1;
		} else if (rhs.size() == 1) {
			a = rhs[0];
		} else {
			a = new_node();
			and_tree(a, std::move(rhs));
		}
		neg_terms.push_back(negate(a));
	}
	if (!positive) {
		// output = -f
		and_tree(2 * output, std::move(neg_terms));
	} else if (neg_terms.size() == 1) {
		record(2 * output, negate(neg_terms[0]), 1);
	} else {
		// output = f = -AND(neg_terms), through a buffer as in or_gate_lits
		int32_t n = new_node();
		and_tree(n, std::move(neg_terms));
		record(2 * output, negate(n), 1);
	}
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
		if ((member(used, v) || member(defined, v)) && !member(is_input, v) && !member(is_output, v)
				&& !member(is_internal, v)) {
			fail("variable " + std::to_string(v) + " of the formula is neither an input nor an output (a gate variable?), but the strategy uses it");
			break;
		}
	if ((int64_t) max_var + num_nodes > MAX_RECORD_VAR)
		fail("too many variables");
	if (!error.empty()) {
		close_circuit();
		return;
	}

	// read the ANDs back
	vector<int32_t> records;
	{
		std::ifstream in(tmp_filename, std::ios::binary);
		records.resize(3 * num_records);
		in.read(reinterpret_cast<char*>(records.data()), records.size() * sizeof(int32_t));
		if ((uint64_t) in.gcount() != records.size() * sizeof(int32_t)) {
			fail("could not read back " + tmp_filename);
			close_circuit();
			return;
		}
	}

	// the record defining each variable and each intermediate node (index + 1,
	// 0 if none)
	vector<uint64_t> var_record((size_t) max_var + 1, 0), node_record((size_t) num_nodes + 1, 0);
	// a definition from the matrix (define_output) wins over the head of the
	// output's decision list: its records come after all others
	for (uint64_t r = 0; r < num_records; ++r) {
		int32_t lhs = records[3 * r];
		if (lhs >= 0 && (lhs >> 1) <= max_var)
			var_record[lhs >> 1] = r + 1;
		else if (lhs < 0)
			node_record[(-lhs) >> 1] = r + 1;
		else
			fail("variable " + std::to_string(lhs >> 1) + " is larger than the largest variable");
	}
	if (!error.empty()) {
		close_circuit();
		return;
	}

	/* Keep only the ANDs in the cone of the outputs: the translator also
	 * writes gates that only its RUP proof needs (phases and effective
	 * literals of merges that no reduction reads, the auxiliary g variables
	 * of merged reductions), and the decision lists of outputs with a
	 * definition. A variable in the cone that is not an input and not
	 * defined is constant false (see the header). Depth-first, so that a
	 * cycle (through a definition) is found. */
	vector<uint8_t> color(num_records, 0); // 0 not seen, 1 on the path, 2 done
	vector<bool> var_seen((size_t) max_var + 1, false);
	vector<int32_t> constants;
	vector<std::pair<uint64_t, int>> path; // record, next operand
	auto enter = [&](int32_t x) {
		uint64_t r;
		if (x >= 0) {
			int32_t v = x >> 1;
			if (v > max_var) {
				fail("variable " + std::to_string(v) + " is larger than the largest variable");
				return;
			}
			if (v == 0)
				return;
			r = var_record[v];
			if (r == 0) {
				if (!var_seen[v] && !member(is_input, v))
					constants.push_back(v);
				var_seen[v] = true;
				return;
			}
		} else {
			r = node_record[(-x) >> 1];
			if (r == 0) {
				fail("an intermediate node is read but not defined");
				return;
			}
		}
		if (color[r - 1] == 1) {
			fail("the strategy has a cycle");
		} else if (color[r - 1] == 0) {
			color[r - 1] = 1;
			path.push_back({r - 1, 0});
		}
	};
	for (int32_t v : outputs) {
		enter(2 * v);
		while (!path.empty() && error.empty()) {
			uint64_t r = path.back().first;
			int operand = path.back().second;
			if (operand < 2) {
				++path.back().second;
				enter(records[3 * r + 1 + operand]);
			} else {
				color[r] = 2;
				path.pop_back();
			}
		}
	}
	if (!error.empty()) {
		close_circuit();
		return;
	}
	std::sort(constants.begin(), constants.end());
	uint64_t num_kept = num_records - std::count(color.begin(), color.end(), 0);

	std::ofstream out(filename);
	out << "aag " << ((int64_t) max_var + num_nodes) << " " << inputs.size() << " 0 "
		<< outputs.size() << " " << (num_kept + constants.size()) << "\n";
	for (int32_t v : inputs)
		out << 2 * v << "\n";
	for (int32_t v : outputs)
		out << 2 * v << "\n";

	// the ANDs in the cone, in the order they were written, numbering
	// intermediate node k as max_var + k
	auto convert = [max_var](int32_t x) -> int64_t {
		if (x >= 0) return x;
		int64_t t = -(int64_t) x;
		return 2 * ((int64_t) max_var + (t >> 1)) + (t & 1);
	};
	for (uint64_t r = 0; r < num_records; ++r)
		if (color[r] != 0)
			out << convert(records[3 * r]) << " " << convert(records[3 * r + 1]) << " " << convert(records[3 * r + 2]) << "\n";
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
	if (!out)
		fail("cannot write " + filename);
}
