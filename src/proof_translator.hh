#ifndef _PROOF_TRANSLATOR_H_
#define _PROOF_TRANSLATOR_H_

#include <cstdlib>
#include <climits>
#include <iomanip>
#include <iostream>
#include <string.h>

#include <fstream>

#include <vector>
#include <unordered_set>
#include <unordered_map>
#include <algorithm>
#include <memory>

// STRUCTS AND CLASSES
// --------------------------------------

#include "types.hh"
#include "sorted_query_oracle.hh"
#include "clause_writer.hh"
#include "cnf_circuit.hh"
#include "circuit_pool.hh"
#include "aiger_circuit.hh"
#include "grat_manager.hh"

#include "defaults.hh"

using std::vector;
using std::unordered_set;
using std::unordered_map;

class ProofTranslator {
public:
	// the CNF certificate; the GRAT hints refer to its clauses (num_clauses)
	CNFCircuit cnf_cert;
	// the strategy as ASCII AIGER <qrp>.aag (-a), or null
	std::unique_ptr<AIGERCircuit> aig;
	// every output of the strategy: all gates go here (cnf_cert, aig)
	CircuitPool circuits;
	ClauseWriter rup;
	ClauseWriter qrat;
	GRATManager gman;
	vector<ofstream> core_writers;

	string qrpfile;
	string qdimacs;

	bool have_formula = true;
	// whether the formula file is QCIR: then only its variables are read (see
	// read_qcir), and have_formula is false
	bool formula_is_qcir = false;
	// of a QCIR formula file: the quantifier of each prefix variable, 'e' or
	// 'a', 0 if none (set by read_qcir, checked by check_qcir_prefix)
	vector<char> qcir_quantifier;
	
	// quantifier data of the variables in the prefix, indexed by variable;
	// entries of variables not in the prefix are not declared (see qinfo)
	vector<qdata> var_data;
	// whether undeclared variables are free variables (see qinfo)
	bool undeclared_are_free = false;
	// the order of literals in clauses (by depth, see LiteralOrder)
	LiteralOrder order {var_data, undeclared_are_free};

	/* The quantifier data of var in a constraint whose primary type is
	 * primary_type. Declared variables have the data of their prefix block.
	 * A gate defined in the trace has its depth between blocks, and is
	 * primary in every constraint: existential in clauses, universal in terms
	 * (as in QLRUP). Any other undeclared variable is
	 *  - a free variable, i.e. existential at depth 0, left of every block,
	 *    if the input is QDIMACS: the trace is in QRP format (DepQBF), or a
	 *    formula file is given;
	 *  - otherwise (a Qute trace without a formula, as for QCIR, whose
	 *    Tseitin variables are not in the prefix) primary in every constraint,
	 *    at the innermost depth UINT_MAX, so that the same name serves as the
	 *    Tseitin variable of clauses and of terms. */
	inline qdata qinfo(OldVar var, int primary_type) const {
		if ((size_t) var < var_data.size()) {
			const qdata& q = var_data[var];
			if (q.declared)
				return q;
			if (q.gate)
				return {q.depth, (uint8_t) primary_type, false, true};
		}
		// the depth (0 or UINT_MAX) as in the literal order
		return {order.depth(var), (uint8_t) (undeclared_are_free ? 0 : primary_type), false, false};
	}

	/* Gates defined in the trace by a line "x <var> <or|and> <lit> ... 0"
	 * (Qute's CEGAR selectors): a fresh variable defined as the OR or AND of
	 * formula literals and earlier gates. Every gate is written to the
	 * certificate as it is read, and its definition lines "o <id> 1 <gate>
	 * <lit> ... 0" are terms that follow from one of the gate's Tseitin
	 * clauses (see define_gate, record_gate_axiom). */
	struct Gate {
		bool is_and;
		vector<OldLit> inputs;
		// the GRAT id of the first of its clauses in the certificate: for
		// k inputs, first_clause + i - 1 is the binary clause of the i-th
		// input, first_clause + k the long clause
		GRAT_ClauseID first_clause;
	};
	unordered_map<OldVar, Gate> gates;
	// the variables of the formula (prefix and matrix), indexed by variable
	vector<bool> in_formula;
	// the variables of the trace lines read so far in the second pass, for
	// the freshness of gates
	vector<bool> seen_in_trace;
	inline static void mark(vector<bool>& set, OldVar var) {
		if ((size_t) var >= set.size())
			set.resize(std::max((size_t) var + 1, 2 * set.size()), false);
		set[var] = true;
	}
	inline static bool member(const vector<bool>& set, OldVar var) {
		return var >= 0 && (size_t) var < set.size() && set[var];
	}
	// reads a gate definition (x line) and writes the gate to the certificate
	bool define_gate(const string& line);
	// checks a definition line of a gate (o line), writes its RUP lemma
	bool record_gate_axiom(QRP_ClauseID id, OldVar gate);
	// for initial terms that cover a matrix clause through a gate (see
	// record_axiom): the check, and the lemma (-s, c_C) by (clause index, s)
	bool gate_inputs_in_clause(const Gate& gate, const vector<OldLit>& clause, vector<size_t>& positions);
	GRAT_ClauseID gate_hit_lemma(OldVar s, size_t clause_idx, GRAT_ClauseID clause_start,
			const vector<size_t>& positions);
	unordered_map<ClauseVarPair, GRAT_ClauseID> gate_hit_lemmas;

	unordered_map<QRP_ClauseID, vector<OldVar>> clause_database;
	// initial terms as they were before the preventive reduction in
	// record_axiom, only for those that it changed
	unordered_map<QRP_ClauseID, vector<OldLit>> unreduced_initial_term;
	vector<QRP_ClauseID> axioms; // when no formula is provided, record axioms here to be printed later
	unordered_map<QRP_ClauseID, QRP_ClauseID> last_use_of;
	unordered_map<QRP_ClauseID, vector<QRP_ClauseID>> sinks_of;
	vector<bool> constraint_type;

	//unordered_map<OldVar, vector<RFAO_node>> countermodel;
	
	/* this contains the ids of clauses that were replaced by 'g' variables,
	 * and thus it makes no sense to print DRAT deletion information for them. */
	unordered_set<QRP_ClauseID> no_delete;

	unordered_map<ClauseVarPair, NewVar> phase;
	unordered_map<VarPhasePair, NewVar> eflit;
	unordered_map<PivotPhasesTuple, NewVar> phase_cache;
	unordered_map<QRP_ClauseID, vector<OldVar>> merged_vars_in;

	// points to the first of the pair of defining clauses for phase in case pivot is false
	unordered_map<PivotPhasePair, GRAT_ClauseID> phase_def;

	// points to the first of the four defining clauses
	unordered_map<NewVar, GRAT_ClauseID> eflit_def; 

	// points to the E-clause that connects eflit to its eflit_left predecessor,
	// the other E-clause has ID + 2
	unordered_map<PivotEflitPair, GRAT_ClauseID> eflit_shortcut; 

	// assuming existential primary type by default, i.e. a false formula
	uint8_t primary_type = 1;
	bool delinfo;
	int verbosity;
	bool extract_core;
	bool proof_is_qrp;
	NewVar CONST_TRUE = 0, CONST_FALSE = 0;
	QRP_ClauseID spare_QRP_IDs[2];
	ClauseCNT num_cnf_clauses = 0;
	size_t last_orig_clause_seen;
	vector<vector<OldLit>> matrix;
	vector<bool> tautological;
	vector<OldVar> clause_tseitin_variables = {};

	struct proof_stats {
		uint64_t num_empty_constraints = 0;
		uint64_t num_proof_lines = 0;
		uint64_t num_core_proof_lines = 0;
		uint64_t num_core_axioms = 0;
		uint64_t num_core_resolutions = 0;
		uint64_t num_core_reduction_steps = 0;
		uint64_t num_core_literal_reductions = 0;
		uint64_t num_core_simple_literal_reductions = 0;
		uint64_t num_core_merged_literal_reductions = 0;
		uint64_t num_core_merge_steps = 0;
		uint64_t num_core_variable_merges = 0;
		uint64_t num_resolution_lemmas = 0;
	} statistics;

	unordered_map<OldVar, uint64_t> rfao_array_length;
	/* The reduced variables whose decision list has an entry that sets
	 * them true or to a phase. The list of any other reduced variable only
	 * sets it false and ends in the open tail, which is false in the AIG
	 * (see AIGERCircuit): it computes the constant false. */
	unordered_set<OldVar> aig_list_not_false;

	inline void print_statistics() {
		double relative_core_size_percent = (100.0 * (double) statistics.num_core_proof_lines) / statistics.num_proof_lines;

		std::cout << std::endl;
		std::cout << "--- PROOF STATS ------------------"  << std::endl;
		std::cout << std::endl;
		std::cout << "Number of empty constraints:       " << statistics.num_empty_constraints              << std::endl;
		std::cout << "Number of core proof lines:        " << statistics.num_core_proof_lines               <<
			std::setprecision(1) << " (" << relative_core_size_percent << "% of the original "
			<< statistics.num_proof_lines << " lines)"               << std::endl;
		std::cout << "Number of core axioms:             " << statistics.num_core_axioms                    << std::endl;
		std::cout << "Number of core resolution steps:   " << statistics.num_core_resolutions               << std::endl;
		std::cout << "Number of core reduction steps:    " << statistics.num_core_reduction_steps           << std::endl;
		std::cout << "Number of core literal reductions: " << statistics.num_core_literal_reductions        << std::endl;
		std::cout << "      of those, simple reductions: " << statistics.num_core_simple_literal_reductions << std::endl;
		std::cout << "                merged reductions: " << statistics.num_core_merged_literal_reductions << std::endl;
		std::cout << "Number of core merge steps:        " << statistics.num_core_merge_steps               << std::endl;
		std::cout << "Number of core variable merges:    " << statistics.num_core_variable_merges           << std::endl;
		std::cout << "Number of resolution lemmas:       " << statistics.num_resolution_lemmas              << std::endl;
		std::cout << std::endl;
		
		vector<uint64_t> array_lengths;
		for (auto entry : rfao_array_length) {
			array_lengths.push_back(entry.second);
		}

		sort(array_lengths.begin(), array_lengths.end());

		if (!array_lengths.empty()) {
			std::cout << "--- MODEL STATS ------------------"  << std::endl;
			std::cout << std::endl;
			std::cout << "Number of non-empty countermodel arrays: " << array_lengths.size()                          << std::endl;
			std::cout << "Longest countermodel array length:       " << array_lengths.back()                          << std::endl;
			std::cout << "               shortest          :       " << array_lengths[0]                              << std::endl;
			std::cout << "               median            :       " << array_lengths[array_lengths.size() / 2]       << std::endl;
			std::cout << std::endl;
		}

	}



	/* *** GRAT stuff ***
	 *
	 * instead of the RFAO arrays, we now only keep track of two sequences ofclause ids,
	 * which encode the current derived equivalence between a variable and its partial
	 * circuit.
	 *
	 * when countermodel_out_var[var] is set to true, prop_pos[var] delivers that to var,
	 * and when it's set to false, prop_neg[var] delivers that to var. In this case, prop_*[var]
	 * must be propagated starting from the end.
	 *
	 * *** */
	unordered_map<OldVar, vector<GRAT_ClauseID>> prop_pos;
	unordered_map<OldVar, vector<GRAT_ClauseID>> prop_neg;
	unordered_map<QRP_ClauseID, GRAT_ClauseID> get_grat_id;
	unordered_map<OldVar, NewVar> countermodel_out_var;
	GRAT_ClauseID conflict_clause;

	// the number of quantifier blocks of the prefix (block d has depth 2d, see qdata)
	uint32_t max_depth = 0;
	NewVar max_var = 0;
	// the largest variable of the formula (prefix and matrix), before any
	// fresh variable
	NewVar formula_max_var = 0;
	// inputs and outputs of the AIGER strategy (aig)
	void set_aiger_interface();
	// whether choose_aiger_outputs runs (off with --aig-no-definitions)
	bool aig_definitions = true;
	/* What decision lists read, for choose_aiger_outputs, recorded only if
	 * it gives definitions (-a, a true formula given as a QDIMACS file).
	 * For each reduction step: the variables reduced, and the existential
	 * variables of the formula that their new decision-list entries read,
	 * apart from existential inputs of gates (see choose_aiger_outputs). */
	bool track_list_reads = false;
	vector<vector<OldVar>> reduction_reduced;
	vector<vector<OldVar>> reduction_reads;
	// for each output of the AIGER strategy, write the smallest of: the
	// constant false (a decision list that only sets false), a definition
	// from the matrix (true QDIMACS formulas), the decision list
	void choose_aiger_outputs();
	inline NewVar get_fresh_variable() { return ++max_var; }
	inline void discard_last_variable() { --max_var; }

	// write_rup, write_qrat, write_grat: whether to write the respective proof
	// file; without the RUP proof, GRAT hints are not written either
	ProofTranslator(const string& qrpfile, const string& qdimacs, int verbosity, bool extract_core, bool aig_strategy,
			bool write_rup = true, bool write_qrat = true, bool write_grat = true) :
		cnf_cert(qrpfile + ".cert"),
		rup(qrpfile + ".rup", write_rup),
		qrat(qrpfile + ".qrat", write_qrat),
		gman(qrpfile + ".grat", GRAT_BUFFER_SIZE, write_rup && write_grat),
		qrpfile(qrpfile),
		qdimacs(qdimacs),
		delinfo(true),
		verbosity(verbosity),
   		extract_core(extract_core)	{

		circuits.add(cnf_cert);
		if (aig_strategy) {
			aig.reset(new AIGERCircuit(qrpfile + ".aag"));
			circuits.add(*aig);
		}
	}

	vector<vector<OldLit>> read_qdimacs();
	bool read_qcir();
	bool check_qcir_prefix();

	/* Warning: the following functions all assume that the underlying qrp ifstream is in a valid
	 * state at the right position in order to extract the right information */

	// skips all comment lines, returns the problem line (p qrp ...)
	bool skip_comments(std::ifstream& qrp);

	size_t parse_num_vars(const string& problem_line);

	// returns a stream position at the and of the prefix (= beginning of the matrix)
	bool read_prefix(std::ifstream& qrp, std::streampos& matrix_begin);
	vector<std::string> prefix_lines; // record the prefix so that it can be printed into the individual cores

	// TODO generalize to return the ids of general sinks, so that partial derivations can be verified
	// parses the DAG structure of the proof into parents_of, returns the ids of empty constraints
	QRP_ClauseID parse_DAG_structure_QRP(std::ifstream& qrp,
			unordered_map<QRP_ClauseID, vector<QRP_ClauseID>>& parents_of);

	vector<QRP_ClauseID> parse_DAG_structure_Qute(std::ifstream& qrp,
			unordered_map<QRP_ClauseID, vector<QRP_ClauseID>>& parents_of);

	bool is_SAT_proof(string& result_line);

	unordered_map<QRP_ClauseID, QRP_ClauseID> find_core(
			const vector<QRP_ClauseID> &empty_constraint,
			unordered_map<QRP_ClauseID, vector<QRP_ClauseID>>& parents_of);

	// reads the literals of a new proof line and the IDs of parent proof lines;
	// returns a reference to the read clause. gate is the gate of a gate
	// definition line (o line), 0 for any other line
	QRP_ClauseID read_proof_line(const char * line,
			QRP_ClauseID& parent_left,
			vector<QRP_ClauseID>& parents_right,
			bool &ctype, OldVar& gate);

	// combines the matrix of qdiamcs with certificate into combined
	void combine(string qdimacs, string certificate, string combined);
	// when no qdimacs given (such as when certifying QCIR) combine with internally discovered axioms
	void combine_internal(string certificate, string combined);

	// proof checking
	
	void pack_prop_sequence(OldVar var, bool pos);
	
	bool record_axiom(QRP_ClauseID current_id);

	int translate_resolution_step(QRP_ClauseID parent_left,
			QRP_ClauseID parent_right,
			QRP_ClauseID resolvent);

	/* Runs of plain resolution steps (no merges, no reductions) within one
	 * proof line. Only the last resolvent of a run is written as a lemma:
	 * with T_0 the run's first left parent and R_1..R_k its right parents,
	 * the lemma T_k is RUP with hint R_k, ..., R_1 and conflict T_0, provided
	 * no right parent contains a variable that was a pivot earlier in the
	 * run. */
	QRP_ClauseID run_end = 0;              // resolvent whose lemma is not yet written, 0 if none
	GRAT_ClauseID run_base = 0;            // GRAT id of T_0
	vector<GRAT_ClauseID> run_rights;      // GRAT ids of R_1..R_k
	unordered_set<OldVar> run_pivots;      // pivot variables of the run
	inline bool is_spare_id(QRP_ClauseID id) { return id == spare_QRP_IDs[0] || id == spare_QRP_IDs[1]; }
	// write the lemma for run_end == id and close the run
	void flush_run(QRP_ClauseID id);

	vector<OldLit> resolve(const vector<OldLit>& c1, const vector<OldLit>& c2, int primary_type);

	int32_t check_resolution(vector<OldLit>& c1, vector<OldLit>& c2, vector<OldLit>& resolvent,
			vector<OldLit>& merged_lits,
			vector<OldLit>& reduced_lits,
			int primary_type);

	int32_t check_reduction(vector<OldLit>& premise, vector<OldLit>& conclusion,
			vector<OldLit>& reduced_lits, int primary_type);

	void split_reduction_step(QRP_ClauseID id, vector<OldLit>& reduced_lits,
			vector<OldLit>& reduced_simple,
			vector<OldLit>& reduced_merged);

	vector<NewVar> shadow(QRP_ClauseID id);

	inline void forget(QRP_ClauseID clause_id);

	// phase functions and co.
	NewVar get_phase(QRP_ClauseID id, OldLit lit);
	void copy_phases(QRP_ClauseID src, QRP_ClauseID dest);
	NewVar make_eflit(OldVar var, NewVar phase_var);
	NewVar get_eflit(OldLit lit, NewVar phi);
	NewVar update_phase(OldLit pivot, NewVar phase_left, NewVar phase_right);

	void push_to_array(OldVar var, NewVar entry, bool term);
	// shortcut for above, where "bool term" is hidden in the sign of entry
	void push_to_array(OldVar var, NewLit entry);

	// verify the QRP proof, extract the countermodel, and create the RUP and GRAT proof
	bool translate();

};

// parse a gate definition "x <var> <or|and> <lit> ... <lit> 0" and a gate
// definition line "o <id> <0|1> <gate> <lit> ... <lit> 0"; false if malformed
bool parse_gate_line(const string& line, OldVar& var, bool& is_and, vector<OldLit>& inputs);
bool parse_gate_axiom_line(const string& line, QRP_ClauseID& id, int& type, OldVar& gate, vector<OldLit>& lits);

// whether the file is QCIR: its first nonblank line is a comment or header (#)
bool is_qcir_file(const string& filename);







template<typename T>
inline
void negate(std::vector<T>& clause) {
	for (size_t i = 0; i < clause.size(); i++)
		clause[i] = -clause[i];
}

inline void ProofTranslator::copy_phases(QRP_ClauseID src, QRP_ClauseID dest) {
	vector<OldLit>& src_clause = clause_database[src];
	for (OldLit lit : src_clause) {
		OldVar var = abs(lit);
		ClauseVarPair dest_key = {dest, var};
		unordered_map<ClauseVarPair, NewVar>::iterator it = phase.find({src, var});
		if (it != phase.end() && phase.find(dest_key) == phase.end()) {
			phase.insert({dest_key, it->second});
			merged_vars_in[dest].push_back(var);
		}
	}
};

inline void ProofTranslator::forget(QRP_ClauseID clause_id) {
	for (OldVar var : merged_vars_in[clause_id]) {
		phase.erase({clause_id, var});
	}
	merged_vars_in.erase(clause_id);
	clause_database.erase(clause_id);
	unreduced_initial_term.erase(clause_id);
	get_grat_id.erase(clause_id);
}

inline string ordinal_suffix(size_t n) {
	if (n == 1)
		return "st";
	if (n == 2)
		return "nd";
	if (n == 3)
		return "rd";
	return "th";
}

#endif
