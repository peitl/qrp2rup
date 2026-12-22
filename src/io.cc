#include "proof_translator.hh"
#include <cctype>
#include <cstdlib>
#include <iomanip>
#include <sstream>
#include <stack>

using std::ifstream;

// skips all comments, then checks whether the input is a QRP, or a Qute-style proof
bool ProofTranslator::skip_comments(std::ifstream& qrp) {
	// TODO core-writing of comments is disabled at the moment, because the number of cores is unknown
	string line;
	while (qrp.peek() == 'c') {
		std::getline(qrp, line);
		/*if (extract_core)
			core_writer << line << std::endl;*/
	}
	if (qrp.peek() == 'p') {
		std::getline(qrp, line);
		/*if (extract_core)
			core_writer << line << std::endl;*/
		// QRP
		return true;
	} else if (qrp.peek() == 'a' || qrp.peek() == 'e') {
		return false;
	} else {
		// TODO: handle syntax error (throw exception?)
		return false;
	}
}

size_t ProofTranslator::parse_num_vars(const string& problem_line) {
	size_t max_var;
	std::istringstream iss(problem_line);
	iss.ignore(6);
	iss >> max_var;
	return max_var;
}

/* Reads the quantifier prefix into var_data and sets matrix_begin to the
 * position after it. Returns false (with a message) if the prefix is
 * malformed: a line not ended by 0, tokens after the 0, a negative variable,
 * or a variable quantified twice. */
bool ProofTranslator::read_prefix(std::ifstream& qrp, std::streampos& matrix_begin) {
	matrix_begin = qrp.tellg();
	string line;
	char last_qtype = 'x';
	char qtype = 'y';
	uint32_t last_qdepth = 0;
	
	while (true) {

		matrix_begin = qrp.tellg();
		qtype = qrp.peek();
		if (qtype != 'a' && qtype != 'e')
			break;

		if (qtype != last_qtype) {
			last_qtype = qtype;
			++last_qdepth;
			if (last_qdepth > max_depth)
				max_depth = last_qdepth;
		}

		OldVar var;
		std::getline(qrp, line);
		// number of cores unknown, cannot write, but
		// TODO write once the number of cores is known
		if (extract_core) {
			prefix_lines.push_back(line);
		}
		std::istringstream iss(line);
		iss.ignore(2);

		bool terminated = false;
		while (iss >> var) {
			if (var == 0) {
				terminated = true;
				break;
			}
			if (var < 0) {
				std::cout << "ERROR: negative variable " << var << " in the prefix, in the line" << std::endl;
				std::cout << line << std::endl;
				return false;
			}
			if ((size_t) var < var_data.size() && var_data[var].declared) {
				std::cout << "ERROR: variable " << var << " is quantified twice in the prefix, in the line" << std::endl;
				std::cout << line << std::endl;
				return false;
			}
			if (var > max_var)
				max_var = var;
			if ((size_t) var >= var_data.size())
				var_data.resize(var + 1, {0, 0, false, false});
			// depth 2d for block d, see qdata
			var_data[var] = {2 * last_qdepth, qtype == 'a', true, false};
		}
		string rest;
		if (!terminated || (iss >> rest)) {
			std::cout << "ERROR: malformed prefix line (" << (terminated ? "tokens after the terminating 0" : "no terminating 0") << "):" << std::endl;
			std::cout << line << std::endl;
			return false;
		}
	}
	return true;
}

/* Reads the literals of a trace line from p up to and including the
 * terminating 0, the first literal (first, nonzero) having been read already,
 * and raises max_var over them: fresh variables must not collide with
 * variables that occur only in constraints outside the core (B22), such as
 * QCIR gate variables. Returns the position after the 0, or NULL if the line
 * has no terminating 0. */
static char* read_literals(long int first, char* p, NewVar& max_var) {
	long int lit = first;
	while (lit != 0) {
		if (std::labs(lit) > max_var)
			max_var = std::labs(lit);
		char* end;
		lit = strtol(p, &end, 10);
		if (end == p)
			return NULL;
		p = end;
	}
	return p;
}

// reads literals up to the terminating 0, which must end the line
static bool read_terminated_literals(std::istringstream& iss, vector<OldLit>& lits) {
	lits.clear();
	long long lit;
	while (iss >> lit) {
		if (lit == 0) {
			string rest;
			return !(iss >> rest);
		}
		if (lit < -INT32_MAX || lit > INT32_MAX)
			return false;
		lits.push_back(lit);
	}
	return false;
}

bool parse_gate_line(const string& line, OldVar& var, bool& is_and, vector<OldLit>& inputs) {
	std::istringstream iss(line);
	string kind, op;
	long long v;
	if (!(iss >> kind) || kind != "x" || !(iss >> v) || v <= 0 || v > INT32_MAX
			|| !(iss >> op) || (op != "or" && op != "and"))
		return false;
	var = v;
	is_and = op == "and";
	return read_terminated_literals(iss, inputs);
}

bool parse_gate_axiom_line(const string& line, QRP_ClauseID& id, int& type, OldVar& gate, vector<OldLit>& lits) {
	std::istringstream iss(line);
	string kind;
	long long i, t, g;
	if (!(iss >> kind) || kind != "o" || !(iss >> i) || i <= 0 || i > UINT32_MAX
			|| !(iss >> t) || (t != 0 && t != 1) || !(iss >> g) || g <= 0 || g > INT32_MAX)
		return false;
	id = i;
	type = t;
	gate = g;
	return read_terminated_literals(iss, lits);
}

vector<QRP_ClauseID> ProofTranslator::parse_DAG_structure_Qute(std::ifstream& qrp,
		unordered_map<QRP_ClauseID, vector<QRP_ClauseID>>& parents_of) {

	string line;
	//QRP_ClauseID empty_constraint_id = 0;
	vector<QRP_ClauseID> empty_constraint_ids;
	int empty_constraint_type = 0;
	while (std::getline(qrp, line)) {

		// a syntax or support error in this line
		auto line_error = [&](const string& message) {
			std::cout << "qrp2rup ERROR: " << message << " (offending line shown below)" << std::endl;
			std::cout << line << std::endl;
			empty_constraint_ids.clear();
			return empty_constraint_ids;
		};

		// a gate definition: not a node of the proof, its variables are not
		// fresh (see define_gate for its checks)
		if (!line.empty() && line[0] == 'x') {
			OldVar var;
			bool is_and;
			vector<OldLit> inputs;
			if (!parse_gate_line(line, var, is_and, inputs))
				return line_error("malformed gate definition, expected x <var> <or|and> <lit> ... <lit> 0");
			max_var = std::max(max_var, var);
			for (OldLit lit : inputs)
				max_var = std::max(max_var, abs(lit));
			continue;
		}

		// a definition line of a gate: a premise-less constraint (see
		// record_gate_axiom for its checks)
		if (!line.empty() && line[0] == 'o') {
			QRP_ClauseID id;
			int type;
			OldVar gate;
			vector<OldLit> lits;
			if (!parse_gate_axiom_line(line, id, type, gate, lits))
				return line_error("malformed gate definition line, expected o <id> <0|1> <gate> <lit> ... <lit> 0");
			if (type == 0)
				return line_error("gate definition clauses (o lines of type 0) are not supported, only terms");
			parents_of[id] = {};
			max_var = std::max(max_var, gate);
			for (OldLit lit : lits)
				max_var = std::max(max_var, abs(lit));
			continue;
		}

		/* Every other line of the proof body is a constraint, which starts
		 * with its id. Anything else (another kind of line, an empty line)
		 * would be read as a constraint with id 0 and rejected later with a
		 * misleading message, or not at all. */
		if (line.empty() || !isdigit((unsigned char) line[0])) {
			std::cout << "qrp2rup ERROR: unknown line kind in the trace: ";
			if (line.empty())
				std::cout << "an empty line";
			else
				std::cout << "a line that starts with '" << line[0] << "', not with a constraint id, x or o";
			std::cout << " (offending line shown below)" << std::endl;
			std::cout << line << std::endl;
			empty_constraint_ids.clear();
			return empty_constraint_ids;
		}

		char * tmp_line;

		QRP_ClauseID id = strtoul(line.c_str(), &tmp_line, 10);
		parents_of[id] = {};

		// skip Qute clause/term flag
		int constraint_type = strtol(tmp_line, &tmp_line, 10);

		long int first_literal_in_constraint = strtol(tmp_line, &tmp_line, 10);
		if (first_literal_in_constraint == 0) {
			// empty clause
			empty_constraint_ids.push_back(id);
			empty_constraint_type = constraint_type;
		} else {
			tmp_line = read_literals(first_literal_in_constraint, tmp_line, max_var);
			if (tmp_line == NULL) {
				std::cout << "Qute-proof syntax error: expected a 0 token (offending line shown below)" << std::endl;
				std::cout << line << std::endl;
				empty_constraint_ids.clear();
				return empty_constraint_ids;
			}
		}

		QRP_ClauseID parent = 0;
		while ((parent = strtoul(tmp_line, &tmp_line, 10)) != 0) {
			parents_of[id].push_back(parent);
		}
	}

	primary_type = empty_constraint_type;

	if (empty_constraint_ids.empty()) {
		std::cout << "Error: no empty constraint found" << std::endl;
	}

	return empty_constraint_ids;
}

QRP_ClauseID ProofTranslator::parse_DAG_structure_QRP(std::ifstream& qrp,
		unordered_map<QRP_ClauseID, vector<QRP_ClauseID>>& parents_of) {

	string line;
	QRP_ClauseID empty_constraint_id = 0;
	while (std::tolower(qrp.peek()) != 'r') {
		std::getline(qrp, line);
		char * tmp_line;

		QRP_ClauseID id = strtoul(line.c_str(), &tmp_line, 10);
		parents_of[id] = {};

		long int first_literal_in_constraint = strtol(tmp_line, &tmp_line, 10);
		if (first_literal_in_constraint == 0) {
			// empty clause
			empty_constraint_id = id;
		} else {
			tmp_line = read_literals(first_literal_in_constraint, tmp_line, max_var);
			if (tmp_line == NULL) {
				std::cout << "QRP syntax error: expected a 0 token (offending line shown below)" << std::endl;
				std::cout << line << std::endl;
				return 0;
			}
		}

		QRP_ClauseID parent = 0;
		while ((parent = strtoul(tmp_line, &tmp_line, 10)) != 0) {
			parents_of[id].push_back(parent);
		}
	}

	if (empty_constraint_id == 0) {
		std::cout << "Error: no empty constraint found" << std::endl;
	}

	return empty_constraint_id;
}

bool ProofTranslator::is_SAT_proof(string& result_line) {
	std::transform(result_line.begin(), result_line.end(), result_line.begin(), tolower);
	if (result_line == "r sat") {
		return true;
	}
	// TODO: check whether result_line == "r unsat" ?
	return false;
}

/* clears parents_of
 * and writes to the member variable sinks_of the ids of empty constraints in whose proofs
 * a given core constraint participates */
unordered_map<QRP_ClauseID, QRP_ClauseID> ProofTranslator::find_core(
		const vector<QRP_ClauseID> &empty_constraint_ids,
		unordered_map<QRP_ClauseID, vector<QRP_ClauseID>>& parents_of) {

	unordered_map<QRP_ClauseID, QRP_ClauseID> last_use_of;
	unordered_set<QRP_ClauseID> visited;

	std::stack<QRP_ClauseID, vector<QRP_ClauseID>> core_clauses;
	//for (QRP_ClauseID empty_constraint_id : empty_constraint_ids) {
	for (size_t i = 0; i < empty_constraint_ids.size(); i++) {
		QRP_ClauseID empty_constraint_id = empty_constraint_ids[i];
		core_clauses.push(empty_constraint_id);
		last_use_of[empty_constraint_id] = 0;
		visited.clear();
		visited.insert(empty_constraint_id);
		while (!core_clauses.empty()) {
			QRP_ClauseID current_id = core_clauses.top();
			core_clauses.pop();
			sinks_of[current_id].push_back(i);
			auto pit = parents_of.find(current_id);
			if (pit != parents_of.end()) {
				for (auto parent: pit->second) {
					if (parent) {
						auto it = last_use_of.find(parent);
						if (it != last_use_of.end()) {
							if (current_id > it->second) {
								it->second = current_id;
							}
						} else {
							last_use_of.insert({parent, current_id});
						}
						if (visited.find(parent) == visited.end()) {
							core_clauses.push(parent);
							visited.insert(parent);
						}
					}
				} if (pit->second.empty() && !have_formula && sinks_of[current_id].size() == 1) {
					/* axiom, seen for the first time (sinks_of gets one entry
					 * per core it is in): without a formula file, the core
					 * axioms are the formula clauses of the combined CNF.
					 * With a formula file, num_cnf_clauses already counts the
					 * matrix, and the axioms are part of it. */
					num_cnf_clauses++;
				}
			}
		}
	}

	parents_of.clear();

	return last_use_of;
}

vector<vector<OldLit>> ProofTranslator::read_qdimacs() {
	vector<vector<OldLit>> matrix;
	string line;
	ifstream qbf(qdimacs);
	if (!qbf.good()) {
		// not loading anything
		have_formula = false;
		return matrix;
	}

	// discard everything that is not clauses
	while (std::getline(qbf, line) && (line[0] == 'c' || line[0] == 'p' || line[0] == 'a' || line[0] == 'e')) {}
	do {
		if (!std::all_of(line.begin(), line.end(), isspace)) {
			matrix.push_back({});
			int32_t lit;
			std::istringstream iss(line);
			while(iss >> lit) {
				if (lit != 0) {
					matrix.back().push_back(lit);
					// fresh variables must not collide with variables of the
					// matrix that are not in the prefix (free variables)
					if (abs(lit) > max_var) {
						max_var = abs(lit);
					}
				}
				else {
					break;
				}
			}
		}
	} while (std::getline(qbf, line));		 
	return matrix;
}

bool is_qcir_file(const string& filename) {
	ifstream in(filename);
	string line;
	while (std::getline(in, line)) {
		size_t i = line.find_first_not_of(" \t\r");
		if (i != string::npos)
			return line[i] == '#';
	}
	return false;
}

/* Reads the variables of the QCIR formula file: raises max_var over all of
 * them (prefix, output, gate names and gate inputs), so that fresh variables
 * do not collide with gate variables that the trace does not mention (B22),
 * and records the quantifiers of the prefix in qcir_quantifier, for
 * check_qcir_prefix. The gates are not checked against the trace. Called
 * before the trace is read, so that a file with named variables is refused
 * with this message, not with a syntax error about the trace, which then
 * contains the names (B25). Returns false (with a message) if a variable
 * name is not an integer (named variables are not supported). */
bool ProofTranslator::read_qcir() {
	ifstream in(qdimacs);
	string line;
	while (std::getline(in, line)) {
		size_t i = line.find_first_not_of(" \t\r");
		if (i == string::npos || line[i] == '#')
			continue;
		// "exists(1, 2)", "output(9)": a keyword, then variables;
		// "9 = and(1, -2)": the gate variable, the gate type, the inputs
		bool gate = line.find('=') != string::npos;
		string spaced = line;
		for (char& c : spaced)
			if (c == '(' || c == ')' || c == ',' || c == '=')
				c = ' ';
		std::istringstream iss(spaced);
		string token;
		char quantifier = 0;
		for (size_t k = 0; iss >> token; ++k) {
			if (k == (gate ? 1 : 0)) {
				std::transform(token.begin(), token.end(), token.begin(), tolower);
				if (!gate && (token == "exists" || token == "free"))
					quantifier = 'e';
				else if (!gate && token == "forall")
					quantifier = 'a';
				continue;
			}
			char* end;
			long int lit = strtol(token.c_str(), &end, 10);
			if (end == token.c_str() || *end != '\0') {
				std::cout << "qrp2rup ERROR: QCIR variable names must be integers (named variables are not supported): '"
					<< token << "' in the line" << std::endl;
				std::cout << line << std::endl;
				return false;
			}
			if (std::labs(lit) > max_var)
				max_var = std::labs(lit);
			if (quantifier) {
				if ((size_t) lit >= qcir_quantifier.size())
					qcir_quantifier.resize(lit + 1, 0);
				qcir_quantifier[lit] = quantifier;
			}
		}
	}
	return true;
}

/* Checks that the trace's prefix declares exactly the prefix variables of the
 * QCIR file (read by read_qcir), with the same quantifiers (free variables are
 * existential), so that no gate variable is declared and the AIGER interface
 * is the file's. Returns false (with a message) if not. */
bool ProofTranslator::check_qcir_prefix() {
	size_t n = std::max(qcir_quantifier.size(), var_data.size());
	for (size_t v = 1; v < n; ++v) {
		char in_file = v < qcir_quantifier.size() ? qcir_quantifier[v] : 0;
		char in_trace = v < var_data.size() && var_data[v].declared ? (var_data[v].type == 1 ? 'a' : 'e') : 0;
		if (in_file != in_trace) {
			auto describe = [](char q) { return string(q == 'a' ? "universal" : q == 'e' ? "existential" : "not in the prefix"); };
			std::cout << "qrp2rup ERROR: the prefix of the trace does not match the QCIR file: variable " << v
				<< " is " << describe(in_trace) << " in the trace, " << describe(in_file) << " in the QCIR file" << std::endl;
			return false;
		}
	}
	return true;
}

QRP_ClauseID ProofTranslator::read_proof_line(const char * line,
		QRP_ClauseID& parent_left,
		vector<QRP_ClauseID>& parents_right,
		bool &ctype, OldVar& gate) {

	gate = 0;
	if (!proof_is_qrp && line[0] == 'o') {
		// a gate definition line, already checked by the first pass
		QRP_ClauseID id;
		int type;
		vector<OldLit> lits;
		parse_gate_axiom_line(line, id, type, gate, lits);
		ctype = type;
		mark(seen_in_trace, gate);
		for (OldLit lit : lits)
			mark(seen_in_trace, abs(lit));
		clause_database[id] = std::move(lits);
		parent_left = 0;
		return id;
	}

	char * tmp;
	QRP_ClauseID id = strtoul(line, &tmp, 10);
	clause_database[id] = {};

	if (!proof_is_qrp) {
		// record Qute clause/term flag
		ctype = strtoul(tmp, &tmp, 10);
	} else {
		// a QRP proof has only one type of constraints: clauses for false
		// formulas, terms for true ones
		ctype = primary_type;
	}

	OldLit lit;
	while ((lit = strtol(tmp, &tmp, 10)) != 0) {
		clause_database[id].push_back(lit);
		mark(seen_in_trace, abs(lit));

		// autodetect and save information about auxiliary variables
		/* actually don't do it, as we want to be able to have the same
		 * name for the two types of a Tseitin variable, and distinguish
		 * based on which constraint it is in (automatically)
		OldVar var = abs(lit);
		if (var_data.find(var) == var_data.end()) {
			var_data.insert({var, {max_depth + ctype + 1, ctype}});
		}*/
	}

	parent_left = strtoul(tmp, &tmp, 10);

	QRP_ClauseID parent_right;
	if (parent_left) {
		while ((parent_right = strtoul(tmp, &tmp, 10)) != 0) {
			parents_right.push_back(parent_right);
		}
	}
	return id;
}

void ProofTranslator::combine_internal(string certificate, string combined) {
	CNFCircuit comb(combined);
	ifstream cert(certificate);
	string line;
	ClauseCNT num_clauses = 0;

	do {
		std::getline(cert, line);
	} while (line[0] == 'c');

	{
		std::istringstream iss(line);
		iss.ignore(6);
		iss >> num_clauses;
		iss >> num_clauses;
	}

	// the problem line is a placeholder written by the CNFCircuit constructor,
	// it is filled in at the end
	for (QRP_ClauseID axiom_id : axioms) {
		for (OldLit lit : clause_database[axiom_id]) {
			comb.ofs << lit << " ";
		}
		comb.ofs << "0" << std::endl;
	}
	
	// must filter out clauses which contain CONST_TRUE
	/*vector<NewLit> lits;
	ClauseCNT num_cert_clauses = 0;*/
	while (std::getline(cert, line)) {
		/*std::istringstream iss(line);
		bool is_sat = false;
		NewLit l;
		lits.clear();
		do {
			iss >> l;
			if (l == CONST_TRUE) {
				is_sat = true;
				break;
			} else if (l != CONST_FALSE) {
				lits.push_back(l);
			}
		} while (l != 0);
		if (!is_sat) {
			for (NewLit l : lits) {
				comb.ofs << l << " ";
			}
			comb.ofs << std::endl;
			num_cert_clauses++;
		}*/

		comb.ofs << line << std::endl;
	}

	comb.ofs.seekp(6);
	comb.ofs << std::setw(41) << std::left << std::to_string(max_var) + " " + std::to_string(axioms.size() + num_clauses) << "\n";
}

void ProofTranslator::combine(string qdimacs, string certificate, string combined) {
	ifstream qbf(qdimacs);
	ifstream cert(certificate);
	//ClauseWriter comb(combined);
	CNFCircuit comb(combined);

	string line;
	ClauseCNT num_clauses = 0;

	do {
		std::getline(qbf, line);
	} while (line[0] == 'c');

	do {
		std::getline(cert, line);
	} while (line[0] == 'c');

	{
		std::istringstream iss(line);
		iss.ignore(6);
		iss >> num_clauses;
		iss >> num_clauses;
	}
	
	// the problem line is a placeholder written by the CNFCircuit constructor,
	// it is filled in at the end

	do {
		std::getline(qbf, line);
	} while (line[0] == 'a' || line[0] == 'e');

	vector<int32_t> clause;
	vector<int32_t> top_level_clause;

	size_t tseitin_idx = 0;
	do {
		if (!std::all_of(line.begin(), line.end(), isspace)) {
			if (primary_type == 1) {
				std::istringstream iss(line);
				int32_t lit;
				while (iss >> lit) {
					if (lit != 0)
						clause.push_back(lit);
					else
						break;
				}
				int32_t c = clause_tseitin_variables[tseitin_idx++];
				comb.or_gate(c, clause);
				top_level_clause.push_back(-c);
				clause.clear();
			} else {
				comb.ofs << line << "\n";
				num_clauses++;
			}
		}
	} while (std::getline(qbf, line));

	if (primary_type == 1) {
		// TODO: make this more elegant
		//comb.write_clause(top_level_clause);
		for (OldLit lit : top_level_clause) {
			comb.ofs << lit << " ";
		}
		comb.ofs << " 0\n";
		num_clauses++;
	}

	while (std::getline(cert, line)) {
		comb.ofs << line << "\n";
	}

	comb.ofs.seekp(6);
	comb.ofs << std::setw(41) << std::left << std::to_string(max_var) + " " + std::to_string(num_clauses + comb.num_clauses) << "\n";

}
