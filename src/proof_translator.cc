#include "proof_translator.hh"
#include "defaults.hh"
#include <climits>
#include <iomanip>
#include <limits>

using std::ifstream;

bool ProofTranslator::translate() {

	clock_t start = clock();

	ifstream qrp(qrpfile);

	/*if (extract_core)
		core_writer.open(qrpfile + ".core");*/

	/* TODO: Implement various modes; the advantage is that with some assumptions
	 * on the proof structure, we can avoid memory overhead and even produce slightly
	 * smaller RUP proofs in some cases. */
	// bool implicit_immediate_reductions = false;
	// bool implicit_resolution_reductions = false;

	// read up to the preamble line, discard any comments and determine proof format
	proof_is_qrp = skip_comments(qrp);

	if (verbosity >= 1) {
		std::cout << "--- qrp2rup     ------------------" << std::endl;
		std::cout << std::endl;
		if (proof_is_qrp)
			std::cout << "QRP format detected." << std::endl;
		else
			std::cout << "Qute format detected." << std::endl;
	}

	// parse the preamble line, extract number of variables
	// seems to be unnecessary
	// size_t qbf_num_vars = parse_num_vars(problem_line);

	formula_is_qcir = !qdimacs.empty() && is_qcir_file(qdimacs);
	if (formula_is_qcir && proof_is_qrp) {
		std::cout << "qrp2rup ERROR: a trace in QRP format (DepQBF) cannot come from a QCIR formula" << std::endl;
		circuits.close_circuit();
		return false;
	}
	// of a QCIR file only the variables are read, before the trace (B25)
	if (formula_is_qcir) {
		have_formula = false;
		if (!read_qcir()) {
			circuits.close_circuit();
			return false;
		}
	}

	// read the prefix and store quantifier types and depths of variables into var_data
	std::streampos matrix_begin;
	if (!read_prefix(qrp, matrix_begin)) {
		return false;
	}
	// a QRP trace (DepQBF) or a QDIMACS formula file means QDIMACS input,
	// where variables not in the prefix are free (see qinfo)
	undeclared_are_free = proof_is_qrp || (!qdimacs.empty() && !formula_is_qcir);

	// BEGIN FIRST PASS ---------------------------------
	
	unordered_map<QRP_ClauseID, vector<QRP_ClauseID>> parents_of;

	if (verbosity >= 1)
		std::cout << "Parsing the DAG structure of the proof..." << std::flush;

	clock_t begin = clock();

	QRP_ClauseID empty_constraint_id = 0;
	vector<QRP_ClauseID> empty_constraint_ids;
	if (proof_is_qrp) {
		empty_constraint_id = parse_DAG_structure_QRP(qrp, parents_of);
		string result_line;
		std::getline(qrp, result_line);
		// 1: terms, universal is primary; 0: clauses, existential is primary
		primary_type = is_SAT_proof(result_line) ? 1 : 0;
		if (empty_constraint_id != 0) {
			empty_constraint_ids.push_back(empty_constraint_id);
		}
	} else {
		// this version also sets primary_type
		empty_constraint_ids = parse_DAG_structure_Qute(qrp, parents_of);
	}

	// a syntax error, or no empty constraint (primary_type is then only its
	// default, so the note below would be wrong)
	if (empty_constraint_ids.empty()) {
		std::cerr << "FAIL" << std::endl;
		circuits.close_circuit();
		rup.ofs.close();
		/*if (extract_core)
			core_writer.close();*/
		return false;
	}

	// The QRAT proof of a term proof (a true formula) would be a refutation of
	// the negated formula (prefix flipped, matrix negated), not a proof about the
	// given formula, so no checker could verify it against the formula. Don't
	// write it.
	if (primary_type == 1 && qrat.enabled) {
		qrat.disable();
		if (verbosity >= 0)
			std::cout << "qrp2rup NOTE: the trace proves the formula true; no QRAT proof is written for true formulas" << std::endl;
	}

	statistics.num_empty_constraints = empty_constraint_ids.size();
	if (extract_core) {
		for (QRP_ClauseID eid : empty_constraint_ids) {
			core_writers.push_back({});
			core_writers.back().open(qrpfile + ".core." + std::to_string(eid));
			for (const string& pline : prefix_lines) {
				core_writers.back() << pline << std::endl;
			}
		}
	}

	// the last empty constraint, but possibly not the only one (for enumeration proofs)
	empty_constraint_id = empty_constraint_ids.back();

	// the largest ID occurring in the proof, as a line or as a premise; lines
	// after the last empty constraint can have larger IDs than it
	QRP_ClauseID max_id = 0;
	for (const auto& entry : parents_of) {
		max_id = std::max(max_id, entry.first);
		for (QRP_ClauseID parent : entry.second) {
			max_id = std::max(max_id, parent);
		}
	}
	// + 3: also make room for the two spare IDs (see spare_QRP_IDs below)
	constraint_type.resize(max_id+3, 0);

	clock_t end = clock();

	if (verbosity >= 1) {
		std::cout << " done (" << std::fixed << std::showpoint << std::setprecision(2) <<double(end-begin) / CLOCKS_PER_SEC << "s)" << std::endl;
		std::cout << std::endl;
	}

	// used for intermediate learned constraints, every constraint must formally have an id
	// they must not collide with any ID in the proof
	spare_QRP_IDs[0] = max_id + 1;
	spare_QRP_IDs[1] = max_id + 2;

	// load the formula from the QDIMACS file, it's necessary in every case;
	// of a QCIR file only the variables are read (read_qcir, above)
	if (formula_is_qcir) {
		if (!check_qcir_prefix()) {
			circuits.close_circuit();
			return false;
		}
	} else {
		matrix = read_qdimacs(); // sets have_formula accordingly
	}
	formula_max_var = max_var;
	// the variables of the formula: of the prefix, and of the matrix (free
	// variables), if the formula file is read
	for (OldVar v = 1; (size_t) v < var_data.size(); ++v)
		if (var_data[v].declared)
			mark(in_formula, v);
	for (const vector<OldLit>& clause : matrix)
		for (OldLit l : clause)
			mark(in_formula, abs(l));
	if (aig && !have_formula && !formula_is_qcir) {
		std::cout << "qrp2rup ERROR: the AIGER strategy (-a) needs the formula file (QDIMACS or QCIR)" << std::endl;
		circuits.close_circuit();
		return false;
	}
	if (have_formula) {
		num_cnf_clauses = matrix.size();

		if (primary_type == 1) {
			// recalculate num_cnf_clauses
			for (auto& c : matrix) {
				num_cnf_clauses += c.size();
				clause_tseitin_variables.push_back(get_fresh_variable());
			}
			// top level clause
			++num_cnf_clauses;
		} else {
			// in the unsat case, we need to sort the clauses of the matrix and remove duplicates
			// for efficient comparisons 
			// however, careful, because in the sat case, they must not be sorted!
			for (auto& c : matrix) {
				sort(c.begin(), c.end(), order);
				c.resize(std::distance(c.begin(), std::unique(c.begin(), c.end())));
			}
		}
	}

	last_use_of = find_core(empty_constraint_ids, parents_of);
	
	// END FIRST PASS	---------------------------------
	qrp.clear();
	qrp.seekg(matrix_begin);

	// read and translate the actual proof
	begin = clock();

	// define an auxiliary variable that holds the value 1
	//CONST_TRUE = get_fresh_variable();
	CONST_TRUE = INT_MAX;
	CONST_FALSE = -CONST_TRUE;
	circuits.set_constants(CONST_TRUE, CONST_FALSE);
	//cert.and_gate(CONST_TRUE, {});
	//std::cout << "CONST_TRUE = " << CONST_TRUE << std::endl;

	//grat_proof = {6, 0};
	gman.open_proof();
	conflict_clause = 0;
	//gman.unit_clause(num_cnf_clauses + cert.num_clauses); // declare CONST_TRUE unit

	track_list_reads = aig && aig_definitions && have_formula && primary_type == 1;

	if (have_formula && primary_type == 1) {
		// the following can happen:
		// Suppose the true QBF F has a tautological clause C that is discarded in
		// preprocessing by the QBF solver. Later, the solver comes up with an initial term T that
		// doesn't hit C, which is OK, because C is no longer in the matrix, but T will not be
		// verified correctly. Therefore we first derive unit clauses that say that every
		// tautological clause is always satisfied.
		GRAT_ClauseID current_clause = 1;
		tautological.resize(matrix.size(), false);
		for (size_t clause_idx = 0; clause_idx < matrix.size(); ++clause_idx) {
			vector<OldLit>& clause = matrix[clause_idx];
			unordered_set<OldLit> clause_as_set(clause.begin(), clause.end());
			size_t i = 0;
			for (i = 0; i < clause.size(); ++i) {
				if (clause_as_set.count(-clause[i])) {
					tautological[clause_idx] = true;
					break;
				}
			}
		
			if (tautological[clause_idx]) {
				size_t j = i + 1;
				while (clause[j] != -clause[i]) {
					++j;
				}
				rup.write_clause<OldLit>({clause_tseitin_variables[clause_idx]});
				gman.open_rup_lemma(-rup.num_clauses);
				gman.unit(current_clause + i);
				gman.close_rup_lemma(current_clause + j);

				gman.unit_clause(-rup.num_clauses);
			}
			current_clause += clause.size() + 1;
		}
	}

	last_orig_clause_seen = 0;

	string line;
	QRP_ClauseID temporary_parent_left = 0, temporary_resolvent = 0;

	size_t last_threshold = 1;
	size_t threshold = 1;

	while (std::getline(qrp, line)) {
		// not sure what to do about this in the case of multiple cores
		/*if (line[0] == 'r') {
			if (extract_core)
				core_writer << line << std::endl;
			continue;
		}*/

		// a gate definition, whether the gate is in the core or not
		if (!proof_is_qrp && line[0] == 'x') {
			if (!define_gate(line)) {
				return false;
			}
			for (ofstream& core_writer : core_writers) {
				core_writer << line << std::endl;
			}
			continue;
		}

		QRP_ClauseID parent_left;
		vector<QRP_ClauseID> parents_right;
		bool ctype;
		OldVar gate;
		QRP_ClauseID current_id = read_proof_line(line.c_str(), parent_left, parents_right, ctype, gate);
		constraint_type[current_id] = ctype;

		++statistics.num_proof_lines;

		if (last_use_of.find(current_id) == last_use_of.end()) {
			clause_database.erase(current_id);
			continue;
		}

		++statistics.num_core_proof_lines;

		if (extract_core) {
			for (size_t i : sinks_of[current_id]) {
				core_writers[i] << line << std::endl;
			}
		}

		if (ctype == 1) {
			negate(clause_database[current_id]);
		}

		sort_and_remove_duplicate_literals(clause_database[current_id], order);

		if (parent_left == 0) {
			// input clause / initial term / definition line of a gate
			if (gate != 0 ? !record_gate_axiom(current_id, gate) : !record_axiom(current_id)) {
				return false;
			}
			if (!have_formula) {
				/* we don't have a separate formula file (probably because using QCIR)
				 * so we have to log axioms. We do it like this:
				 * 	 set last_use_of to 0, so that the constraint doesn't get deleted
				 * 	 push the id to a list of axioms
				 */
				last_use_of[current_id] = 0;
				axioms.push_back(current_id);
			}

		} else {
			if (parents_right.empty()) {
				// reduction step
				if (translate_resolution_step(parent_left, 0, current_id) != 0) {
					std::cout << "the failed step was a reduction step" << std::endl;
					return false;
				}
			} else {
				size_t i = 0;
				int spare_QRP_ID_idx = 0;
				temporary_parent_left = parent_left;
				while (i < parents_right.size() - 1) {
					temporary_resolvent = spare_QRP_IDs[spare_QRP_ID_idx];
					constraint_type[temporary_resolvent] = ctype;
					spare_QRP_ID_idx = 1 - spare_QRP_ID_idx;
					// compute resolution of temporary_parent_left and parents_right[i]
					// into clause_database[temporary_resolvent]
					
					clause_database[temporary_resolvent] = resolve(
							clause_database[temporary_parent_left],
							clause_database[parents_right[i]],
							constraint_type[parents_right[i]]
							);
					
					int result = translate_resolution_step(temporary_parent_left, parents_right[i], temporary_resolvent);
					if (temporary_parent_left != parent_left) {
						forget(temporary_parent_left);
					}

					// TODO: implement proper exception handling
					if (result != 0) {
						std::cout << "intermediate resolution failed" << std::endl;
						std::cout << "learned clause id: " << current_id << std::endl;
						std::cout << "parent_right: " << parents_right[i] <<
							" (" << (i+2) << ordinal_suffix(i+2) <<
							" in that derivation)" << std::endl;
						return false;
					}

					++i;
					temporary_parent_left = temporary_resolvent;
				}

				int result = translate_resolution_step(temporary_parent_left, parents_right.back(), current_id);
				// TODO: implement proper exception handling
				if (result != 0) {
					std::cout << "intermediate resolution failed" << std::endl;
					std::cout << "learned clause id: " << current_id << std::endl;
					std::cout << "parent_right: " << parents_right[i] <<
						" (" << (i+2) << ordinal_suffix(i+2) <<
						" in that derivation)" << std::endl;
					return false;
				}

				if (temporary_parent_left != parent_left) {
					forget(temporary_parent_left);
				}

				vector<GRAT_ClauseID> to_delete;

				unordered_map<QRP_ClauseID, QRP_ClauseID>::iterator it = last_use_of.find(parent_left);
				if (it->second == current_id) {
					last_use_of.erase(it);
					if (delinfo) {
						if (!no_delete.erase(parent_left)) {
							to_delete.push_back(get_grat_id[parent_left]);
						}
					}
					forget(parent_left);
				}
				for (QRP_ClauseID parent_right : parents_right) {
					it = last_use_of.find(parent_right);
					if (it->second == current_id) {
						last_use_of.erase(it);
						if (delinfo) {
							if (!no_delete.erase(parent_right)) {
								to_delete.push_back(get_grat_id[parent_right]);							
							}
						}
						forget(parent_right);
					}
				}
			}
		}

		if (clause_database[current_id].size() <= delinfo) {
			no_delete.insert(current_id);
		}

		if (gman.grat_proof.size() > gman.max_capacity) {
			gman.dump_buffer();
		}

		if (verbosity >= 2) {
			if (statistics.num_core_proof_lines >= threshold) {
				std::cout << "INFO: " << statistics.num_core_proof_lines << " core proof lines processed.";
				std::cout << " The GRAT proof buffer now has " << gman.grat_proof.size() << " entries." << std::endl;
				size_t new_threshold = threshold + last_threshold;
				last_threshold = threshold;
				threshold = new_threshold;
			}
		}
	}

	gman.conflict_clause(conflict_clause);

	gman.write_grat_proof(num_cnf_clauses + cnf_cert.num_clauses);

	if (verbosity >= 2) {
		gman.display_grat_proof_human_readable();
	}

	// now encode the countermodels into CNF
	// TODO: implement different types of encoding (quadratic one-sided, multi-gates)
	// now handled by the circuit class, legacy code is stored in circuit.hh 

	if (aig) {
		set_aiger_interface();
		if (aig_definitions)
			choose_aiger_outputs();
	}
	circuits.close_circuit(max_var);
	if (aig && !aig->error.empty()) {
		std::cout << "qrp2rup ERROR: AIGER strategy: " << aig->error << std::endl;
		return false;
	}
	rup.ofs.close();
	for (ofstream& core_writer : core_writers)
		core_writer.close();

	if (have_formula) {
		combine(qdimacs, qrpfile + ".cert", qrpfile + ".cnf");
	} else {
		combine_internal(qrpfile + ".cert", qrpfile + ".cnf");
	}

	if (verbosity >= 1)
		print_statistics();

	end = clock();
	double t = ((double) end - begin) / CLOCKS_PER_SEC;

	if (verbosity >= 1) {
		std::cout << "---  TIME STATS ------------------" << std::endl;
		std::cout << std::endl;
		std::cout << "Proof translated in " << std::fixed << std::showpoint << std::setprecision(2) << t << " seconds" << std::endl;
		std::cout << "Total time: " << std::fixed << std::showpoint << std::setprecision(2) << ((double)clock() - start) / CLOCKS_PER_SEC << " seconds" << std::endl;
		std::cout << std::endl;
	}

	if (verbosity >= 0) {
		std::cout << "OK"  << std::endl;
	}

	return true;
}




int ProofTranslator::translate_resolution_step(QRP_ClauseID parent_left,
											QRP_ClauseID parent_right,
											QRP_ClauseID resolvent) {

	++statistics.num_core_resolutions;

	vector<OldLit> merged_lits;
	vector<OldLit> reduced_lits;
	vector<OldLit> reduced_simple;
	vector<OldVar> reduced_merged;
	vector<NewVar> auxg; // holds intermediate g-variables for merged reduction steps
	merged_vars_in[resolvent] = {};

	OldLit pivot = 0;
	if (parent_right != 0) {
		// resolvent
		pivot = check_resolution(clause_database[parent_left],
								 clause_database[parent_right],
								 clause_database[resolvent], merged_lits, reduced_lits,
								 constraint_type[parent_right]);
		if (pivot == 0) {
			std::cout << "Failed resolution step with id " << resolvent << std::endl;
			return -1;
		}

		// first update phases, then handle reductions
		// merged_lits contains a single literal for every merged variables,
		// namely one that appears in parent_left
		for (size_t i = 0; i < merged_lits.size(); ++i) {
			OldLit lit = merged_lits[i];
			OldVar var = abs(lit);
			merged_vars_in[resolvent].push_back(var);

			NewVar phase_left = get_phase(parent_left, lit);
			NewVar phase_right = get_phase(parent_right, -lit);

			PivotPhasesTuple cache_key = {pivot, phase_left, phase_right};

			NewVar var_phase;
			unordered_map<PivotPhasesTuple, NewVar>::iterator ppit = phase_cache.find(cache_key);
			if (phase_left == phase_right) {
				// var is in fact not being merged: remove it from merged_lits
				var_phase = phase_left;						
				merged_lits[i] = merged_lits.back();
				merged_lits.pop_back();
				--i;
			} else if (ppit != phase_cache.end()) {
				var_phase = ppit->second;
			} else {
				// QRAT note: update_phase emits QRAT proof
				var_phase = update_phase(pivot, phase_left, phase_right);
			}
			phase.insert({{resolvent, var}, var_phase});
			if (verbosity >= 3)
				std::cout << "Phase of " << var << " in " << resolvent << " is " << var_phase << std::endl;

			NewVar var_eflit;
			unordered_map<VarPhasePair, NewVar>::iterator vpit = eflit.find({var, var_phase});
			if (vpit != eflit.end()) {
				var_eflit = vpit->second;
			} else {
				// QRAT note: make_eflit emits QRAT proof
				var_eflit = make_eflit(var, var_phase);
				eflit.insert({{var, var_phase}, var_eflit});
				// print E-clauses because effective literal was updated
				NewVar eflit_left = get_eflit(lit, phase_left);
				NewVar eflit_right = get_eflit(-lit, phase_right);

				// ##############################################################
				// shortcuts to falsify left parent
				// ##############################################################
				// the sequence of propagations is:
				//	 pivot^0		+  phase_left^f				 =>  var_phase^f  [ phase_def[var_phase]   ]
				//	 eflit_left^1	+  phase_left^f				 =>  var^f		  [ eflit_def[eflit_left]  ] (only if phase_left is non-trivial)
				//	 var_eflit^0	+  var_phase^f	  + var^f	 =>  0			  [ eflit_def[var_eflit]   ]
				//
				//	 pivot^1		+  phase_right^f			 =>  var_phase^f  [ phase_def[var_phase]   ]
				//	 eflit_right^1	+  phase_right^f			 =>  var^f		  [ eflit_def[eflit_right] ] (only if phase_right is non-trivial)
				//	 var_eflit^0	+  var_phase^f	  + var^f	 =>  0			  [ eflit_def[var_eflit]   ]
				// ##############################################################
				
				// TODO: rewrite sequences such as this one into vector.insert(end, initializer_list)
				
				// QRAT all of these RUP lemmas should just be copiable into QRAT
				// if phase_left (phase_right) is non-trivial, we need to make a RUP-style case distinction
				if (phase_left != CONST_TRUE) {
					gman.open_rup_lemma(-(rup.num_clauses+1)); // referencing a not yet written lemma
					if (phase_left != CONST_FALSE) {
						rup.write_clause<NewLit>({var_eflit, pivot, -eflit_left, phase_left});
						qrat.write_clause<NewLit>({var_eflit, pivot, -eflit_left, phase_left});
						gman.unit(phase_def[{pivot, var_phase}] + 1);
						gman.unit(eflit_def[eflit_left] + 0);
					} else {
						rup.write_clause<NewLit>({var_eflit, pivot, -eflit_left});
						qrat.write_clause<NewLit>({var_eflit, pivot, -eflit_left});
						gman.unit(phase_def[{pivot, var_phase}] + 0);
						// eflit_left has no def, so nothing to prop
					}
					gman.close_rup_lemma(eflit_def[var_eflit] + 2);
				}

				if (phase_left != CONST_FALSE) {
					rup.write_clause<NewLit>({var_eflit, pivot, -eflit_left});
					qrat.write_clause<NewLit>({var_eflit, pivot, -eflit_left});
					gman.open_rup_lemma(-rup.num_clauses);
					if (phase_left != CONST_TRUE) {
						gman.unit(-(rup.num_clauses - 1));
						gman.unit(eflit_def[eflit_left] + 1);
					}
					gman.unit(phase_def[{pivot, var_phase}] + 0);
					gman.close_rup_lemma(eflit_def[var_eflit] + 3);
				}					

				eflit_shortcut[{pivot, var_eflit}] = rup.num_clauses;

				// shortcuts to falsify right parent
				if (phase_right != CONST_TRUE) {
					gman.open_rup_lemma(-(rup.num_clauses+1)); // referencing a not yet written lemma
					if (phase_right != CONST_FALSE) {
						rup.write_clause<NewLit>({var_eflit, -pivot, -eflit_right, phase_right});
						qrat.write_clause<NewLit>({var_eflit, -pivot, -eflit_right, phase_right});
						gman.unit(phase_def[{-pivot, var_phase}] + 1);
						gman.unit(eflit_def[eflit_right] + 0);
					} else {
						rup.write_clause<NewLit>({var_eflit, -pivot, -eflit_right});
						qrat.write_clause<NewLit>({var_eflit, -pivot, -eflit_right});
						gman.unit(phase_def[{-pivot, var_phase}] + 0);
						// eflit_right has no def so nothing to prop
					}
					gman.close_rup_lemma(eflit_def[var_eflit] + 2);
				}

				if (phase_right != CONST_FALSE) {
					rup.write_clause<NewLit>({var_eflit, -pivot, -eflit_right});
					qrat.write_clause<NewLit>({var_eflit, -pivot, -eflit_right});
					gman.open_rup_lemma(-rup.num_clauses);
					if (phase_right != CONST_TRUE) {
						gman.unit(-(rup.num_clauses - 1));
						gman.unit(eflit_def[eflit_right] + 1);
					}
					gman.unit(phase_def[{-pivot, var_phase}] + 0);
					gman.close_rup_lemma(eflit_def[var_eflit] + 3);
				}

				eflit_shortcut[{-pivot, var_eflit}] = rup.num_clauses;
			}
			if (verbosity >= 3)
				std::cout << "Phase of " << var << " in " << resolvent << " is " << var_phase << std::endl;
		}
		// carry over phases of already merged literals that are not being merged now
		copy_phases(parent_left, resolvent);
		copy_phases(parent_right, resolvent);
	} else {
		int32_t reduction_ok;
		auto unreduced = unreduced_initial_term.find(parent_left);
		if (unreduced == unreduced_initial_term.end()) {
			reduction_ok = check_reduction(clause_database[parent_left], clause_database[resolvent], reduced_lits, constraint_type[resolvent]);
		} else {
			/* The premise is an initial term that record_axiom has already
			 * reduced preventively, possibly further than the solver does here
			 * (DepQBF does). Check the step as the solver recorded it, against
			 * the unreduced term. The conclusion then contains every literal of
			 * the preventive reduct, so the step is translated as a weakening
			 * of the reduct, with no literals left to reduce. */
			vector<OldLit> reduced_from_unreduced;
			reduction_ok = check_reduction(unreduced->second, clause_database[resolvent], reduced_from_unreduced, constraint_type[resolvent]);
			if (reduction_ok == 1) {
				for (OldLit lit : clause_database[parent_left]) {
					if (!has_literal(clause_database[resolvent], lit, order)) {
						// cannot happen if the preventive reduction is maximal
						reduction_ok = -3;
						break;
					}
				}
			}
		}
		if (reduction_ok != 1) {
			std::cout << "Failed reduction step with id " << resolvent << " (error code " << reduction_ok << ")" << std::endl;
			return -1;
		}
		copy_phases(parent_left, resolvent);
	}

	split_reduction_step(resolvent, reduced_lits, reduced_simple, reduced_merged);
	// TODO: avoid the computation of the shadow clause if not necessary
	vector<NewVar> shadcls = shadow(resolvent);

	// for QRAT, we need everything
	vector<NewLit> qrat_clause = shadcls;
	for (NewLit lit : reduced_simple) {
		qrat_clause.push_back(lit);
	}
	for (NewLit lit : reduced_merged) {
		// need to push eflits here
		qrat_clause.push_back(get_eflit(lit, get_phase(resolvent, lit)));
	}

	// compute the propagation sequence for newly merged literals
	// the "left" ("right") sequence is what propagates when the left (right) pivot and the new merged literals are falsified
	vector<GRAT_ClauseID> merge_propagation_sequence_left;
	vector<GRAT_ClauseID> merge_propagation_sequence_right;
	for (NewLit merged_lit : merged_lits) {

		++statistics.num_core_variable_merges;

		NewVar merged_eflit = get_eflit(merged_lit, get_phase(resolvent, merged_lit));
		merge_propagation_sequence_left.push_back(-eflit_shortcut[{pivot, merged_eflit}]);
		merge_propagation_sequence_right.push_back(-eflit_shortcut[{-pivot, merged_eflit}]);
	}

	if (!merged_lits.empty()) {
		++statistics.num_core_merge_steps;
	}

	/* A plain step only extends the current run of its proof line. Every
	 * other step refers to its left parent's lemma, so a pending run ending
	 * in the left parent is written first. So is a run that a right parent
	 * would break by containing an earlier pivot variable of the run. */
	bool plain = parent_right != 0 && merged_lits.empty() && reduced_lits.empty() && !shadcls.empty();
	if (run_end != 0 && run_end == parent_left) {
		bool breaks_run = !plain;
		for (size_t i = 0; !breaks_run && i < clause_database[parent_right].size(); ++i) {
			breaks_run = run_pivots.count(abs(clause_database[parent_right][i])) > 0;
		}
		if (breaks_run) {
			flush_run(parent_left);
		}
	}

	/* if there are any reduced literals, create the corresponding g_i variables
	 * and update the countermodel circuits, else just print the shadow clause. */
	if (!reduced_lits.empty()) {

		++statistics.num_core_reduction_steps;

		/* The new entries of the reduced variables read g, the shadow of the
		 * conclusion: its literals, and effective literals of its merged
		 * variables, which read the variable and its phase; the entries of a
		 * merged reduced variable also read its own phase. A phase reads
		 * pivots, which are universal or gates (primary in terms). (The
		 * auxiliary g variables of merged reductions, which read the other
		 * variables reduced here, serve only the RUP proof.) */
		if (track_list_reads) {
			reduction_reduced.push_back({});
			reduction_reads.push_back({});
			for (OldLit lit : reduced_lits) {
				reduction_reduced.back().push_back(abs(lit));
			}
			for (OldLit lit : clause_database[resolvent]) {
				OldVar var = abs(lit);
				if (!gates.count(var) && qinfo(var, primary_type).type != primary_type) {
					reduction_reads.back().push_back(var);
				}
			}
		}

		// initialize all g-variables
		NewVar g = get_fresh_variable();
		circuits.or_gate(g, shadcls);

		// the current clause is at the end of the certificate at the moment
		GRAT_ClauseID current_grat_id = cnf_cert.num_clauses + num_cnf_clauses;
		get_grat_id[resolvent] = current_grat_id;

		if (shadcls.empty()) {
			conflict_clause = current_grat_id;
		}

		// avoid creation of new variable when shadow clause is unit or empty, but that complicates things
		/*if (shadcls.size() > 0) {
			if (shadcls.size() > 1) {
				g = get_fresh_variable();
				num_cert_clauses += define_variable_clause(cnf, g, shadcls);
			} else {
				has_unit_conclusion = true;
				g = shadcls[0];
			}
		} else {
			has_empty_conclusion = true;
		}*/

		auxg.push_back(g);

		// create intermediate g-variables for every reduced merged variable
		// also compute how falsifying later gvars propagates earlier gvars
		vector<GRAT_ClauseID> gvar_downwards_propagation_sequence;
		vector<GRAT_ClauseID> gvar_downwards_shortcut_sequence;
		vector<GRAT_ClauseID> gvar_eflit_falsification_sequence;
		vector<GRAT_ClauseID> gvar_definition_conflict_clause;
		
		for (OldVar var : reduced_merged) {

			NewVar last_aux = auxg.back();
			auxg.push_back(get_fresh_variable());
			// define next_g = last_g | eflit(var, phase(id, var))
			circuits.or_gate(auxg.back(), {last_aux, get_eflit(var, get_phase(resolvent, var))});
			gvar_downwards_propagation_sequence.push_back(cnf_cert.num_clauses + num_cnf_clauses - 2);
			gvar_eflit_falsification_sequence.push_back(cnf_cert.num_clauses + num_cnf_clauses - 1);
			gvar_definition_conflict_clause.push_back(cnf_cert.num_clauses + num_cnf_clauses);
			if (gvar_downwards_propagation_sequence.size() > 1) {
				// the downwards shortcut clause from -g_k to -g, k > 1
				rup.write_clause<NewLit>({auxg.back(), -g});

				gman.open_rup_lemma(-rup.num_clauses);
				gman.unit(gvar_downwards_propagation_sequence.back());
				gman.close_rup_lemma(gvar_downwards_shortcut_sequence.back());
				
				gvar_downwards_shortcut_sequence.push_back(-rup.num_clauses);
			} else {
				gvar_downwards_shortcut_sequence.push_back(gvar_downwards_propagation_sequence.back());
			}
		}

		// setting (-g) propagates the negation of the current clause via the 2-clauses
		vector<GRAT_ClauseID> g_def_propagation_sequence;

		for (GRAT_ClauseID g_binclause_id = current_grat_id - shadcls.size(); g_binclause_id < current_grat_id; ++g_binclause_id) {
			g_def_propagation_sequence.push_back(g_binclause_id);
		}

		// handle the simple part of the reduction step
		// compute the countermodel and the propagation sequence
		vector<GRAT_ClauseID> reduction_propagation_sequence;

		for (OldLit lit : reduced_simple) {

			++statistics.num_core_literal_reductions;
			++statistics.num_core_simple_literal_reductions;

			OldVar var = abs(lit);

			if (prop_pos.find(var) == prop_pos.end()) {
				prop_pos[var] = {};
				rfao_array_length[var] = 0;
			}
			if (prop_neg.find(var) == prop_neg.end()) {
				prop_neg[var] = {};
			}

			++rfao_array_length[var];
			// the entry sets var true (OR(-g, new_out) below) if lit < 0
			if (lit < 0)
				aig_list_not_false.insert(var);

			/* out_var is the variable representing the yet unknown partial
			 * countermodel circuit for var (by default var)
			 *
			 * since all the previous (g) unit clauses are in the proof,
			 * the value of var is equivalent to out_var via the prop clauses */ 
			NewVar out_var = var;
			auto found = countermodel_out_var.find(var);
			if (found != countermodel_out_var.end()){
				out_var = found->second;
			}

			/* new_out will be the new out_var, representing the smaller
			 * unknown circuit */
			NewVar new_out = get_fresh_variable();

			if (lit < 0) {
				// first pack the pertinent prop sequence if it is too long
				if (prop_pos[var].size() >= PROP_PACKING_THRESHOLD)
					pack_prop_sequence(var, true);

				circuits.or_gate(out_var, {-g, new_out});
				reduction_propagation_sequence.push_back(cnf_cert.num_clauses + num_cnf_clauses - 2);
				reduction_propagation_sequence.insert(reduction_propagation_sequence.end(),
						prop_pos[var].rbegin(),
						prop_pos[var].rend());

				/*auto prop_clause = prop.find(var);
				if (prop_clause != prop.end()) {
					reduction_propagation_sequence.push_back(prop_clause->second[0]);
				}*/
			} else {
				// first pack the pertinent prop sequence if it is too long
				if (prop_neg[var].size() >= PROP_PACKING_THRESHOLD)
					pack_prop_sequence(var, false);

				circuits.and_gate(out_var, {g, new_out});
				reduction_propagation_sequence.push_back(cnf_cert.num_clauses + num_cnf_clauses - 2);
				reduction_propagation_sequence.insert(reduction_propagation_sequence.end(),
						prop_neg[var].rbegin(),
						prop_neg[var].rend());
				/*auto prop_clause = prop.find(var);
				if (prop_clause != prop.end()) {
					reduction_propagation_sequence.push_back(prop_clause->second[1]);
				}*/
			}
			countermodel_out_var[var] = new_out;
		} 

		// gvar = shadow resolvent after reducing everything simple
		NewVar gvar = auxg.back();
		auxg.pop_back();
		gvar_downwards_shortcut_sequence.pop_back();

		if (!merged_lits.empty()) {
			// here gvar is guaranteed to be non-zero, because there were merges, but
			// we have not reduced them yet (gvar = clause after reducing simple literals)

			rup.write_clause<NewLit>({pivot, gvar});
			//QRAT: instead of gvar we need the full shadow clause, including eflits, including reduced simple
			//we will chop off reduced merged literals from this one by one, always copying all reduced simple.
			//This way we will finally arrive at a reducible clause that will give the clause represented by g
			//along the way we want to avoid the auxiliary g-something variables, including g itself
			qrat << pivot << " "; qrat.write_clause(qrat_clause);

			gman.open_rup_lemma(-rup.num_clauses);
			gman.rev_unit_sequence(gvar_downwards_propagation_sequence);
			gman.rev_unit_sequence(gvar_eflit_falsification_sequence);
			gman.unit_sequence(g_def_propagation_sequence);
			gman.unit_sequence(reduction_propagation_sequence);
			gman.unit_sequence(merge_propagation_sequence_left);
			gman.close_rup_lemma(get_grat_id[parent_left]);
			//grat_proof.insert(grat_proof.end(), gvar_downwards_propagation_sequence.rbegin(), gvar_downwards_propagation_sequence.rend());
			//grat_proof.insert(grat_proof.end(), gvar_eflit_falsification_sequence.rbegin(), gvar_eflit_falsification_sequence.rend());
			//grat_proof.insert(grat_proof.end(), g_def_propagation_sequence.begin(), g_def_propagation_sequence.end());
			//grat_proof.insert(grat_proof.end(), reduction_propagation_sequence.begin(), reduction_propagation_sequence.end());
			//grat_proof.insert(grat_proof.end(), merge_propagation_sequence_left.begin(), merge_propagation_sequence_left.end());
			//grat_proof.push_back(0);
			//grat_proof.push_back(get_grat_id[parent_left]);

			rup.write_clause<NewLit>({gvar});
			qrat.write_clause(qrat_clause);

			gman.open_rup_lemma(-rup.num_clauses);
			gman.unit(-(rup.num_clauses - 1));
			gman.rev_unit_sequence(gvar_downwards_propagation_sequence);
			gman.rev_unit_sequence(gvar_eflit_falsification_sequence);
			gman.unit_sequence(g_def_propagation_sequence);
			gman.unit_sequence(reduction_propagation_sequence);
			gman.unit_sequence(merge_propagation_sequence_right);
			gman.close_rup_lemma(get_grat_id[parent_right]);

			gman.unit_clause(-rup.num_clauses);

		} else {
			// no merges in this resolultion step
			rup.write_clause<NewLit>({gvar});
			qrat.write_clause(qrat_clause);

			gman.open_rup_lemma(-rup.num_clauses);
			gman.rev_unit_sequence(gvar_downwards_propagation_sequence);
			gman.rev_unit_sequence(gvar_eflit_falsification_sequence);
			gman.unit_sequence(g_def_propagation_sequence);
			gman.unit_sequence(reduction_propagation_sequence);

			// if this is a resolution step with reduction, additionally one of the parents propagates
			if (parent_right) {
				gman.unit(get_grat_id[parent_right]);
			}

			gman.close_rup_lemma(get_grat_id[parent_left]);

			// mark the newly added clause as unit
			gman.unit_clause(-rup.num_clauses);
		}

		gvar_downwards_propagation_sequence.clear();
		gvar_eflit_falsification_sequence.clear();

		// handle the part with reduced merged literals
		for (vector<OldVar>::reverse_iterator rit = reduced_merged.rbegin(); rit != reduced_merged.rend(); rit++) {

			++statistics.num_core_literal_reductions;
			++statistics.num_core_merged_literal_reductions;

			OldVar var = *rit;

			if (prop_pos.find(var) == prop_pos.end()) {
				prop_pos[var] = {};
				rfao_array_length[var] = 0;
			}
			if (prop_neg.find(var) == prop_neg.end()) {
				prop_neg[var] = {};
			}

			rfao_array_length[var] += 2;
			// the entries set var to a phase, not a constant
			aig_list_not_false.insert(var);

			NewVar var_phase = get_phase(resolvent, var);
			gvar = auxg.back();
			auxg.pop_back();
			qrat_clause.pop_back();

			NewVar out_var = var;
			auto found = countermodel_out_var.find(var);
			if (found != countermodel_out_var.end()){
				out_var = found->second;
			}
			
			// create the f' variables and push both entries to the countermodel
			NewVar f1 = get_fresh_variable();
			NewVar f2 = get_fresh_variable();
			// TODO: cache the outcome of the following definitions based on the phase variable
			// challenge: we need to know which clauses propagate f1 and f2 for the GRAT proof
			circuits.or_gate(f1, {g, -var_phase});
			circuits.or_gate(f2, {g, var_phase});

			// new_out := f1 & ( -f2 | ... )
			NewVar new_out1 = get_fresh_variable();
			NewVar new_out2 = get_fresh_variable();
			circuits.and_gate(out_var, {f1, new_out1});
			circuits.or_gate(new_out1, {-f2, new_out2});

			//auto prop_clause = prop.find(var);
			
			// first pack prop sequences if they are too long
			if (prop_pos[var].size() >= PROP_PACKING_THRESHOLD)
				pack_prop_sequence(var, true);
			if (prop_neg[var].size() >= PROP_PACKING_THRESHOLD)
				pack_prop_sequence(var, false);

			// var will later be reduced
			// for it to be reducible we must start with the rightmost reduced_merged variable
			rup.write_clause<NewLit>({gvar, -var_phase});

			// QRAT TODO here we need to have the clause {gvar, var, -var_phase} because we don't have strategy
			qrat_clause.push_back(-var_phase);
			qrat_clause.push_back(var);
			qrat.write_clause(qrat_clause);
			qrat_clause.pop_back();

			// now explicitly reduce var in QRAT
			// QRAT: universal reduction requires that reduced_merged is
			// traversed from right to left; it is sorted by quantifier depth
			// because clauses are (LiteralOrder)
			qrat << "u " << var << " "; qrat.write_clause(qrat_clause); 
			qrat_clause.pop_back(); // phase literal no longer needed in qrat_clause


			gman.open_rup_lemma(-rup.num_clauses);
			//grat_proof.insert(grat_proof.end(), gvar_downwards_propagation_sequence.rbegin(), gvar_downwards_propagation_sequence.rend());
			if (!gvar_downwards_shortcut_sequence.empty()) {
				gman.unit(gvar_downwards_shortcut_sequence.back()); // g := false
			}
			gman.unit(cnf_cert.num_clauses + num_cnf_clauses - 9); // f1 := false
			gman.unit(cnf_cert.num_clauses + num_cnf_clauses - 5); // out_var := false
			gman.rev_unit_sequence(prop_neg[var]);
			/*if (prop_clause != prop.end()) {
				grat_proof.push_back(prop_clause->second[1]);
			}*/
			gman.unit(eflit_def[get_eflit(var, var_phase)] + 1);
			gman.close_rup_lemma(gvar_definition_conflict_clause.back());

			rup.write_clause<NewLit>({gvar});

			// QRAT: here we need to have the clause {gvar, -var} because we don't have strategy
			// the conflicting phase literal is propagated from the previos clause
			qrat_clause.push_back(-var);
			qrat.write_clause(qrat_clause);
			qrat_clause.pop_back();

			// QRAT: universal reduction requires that reduced_merged is
			// traversed from right to left; it is sorted by quantifier depth
			// because clauses are (LiteralOrder)

			qrat << "u " << -var << " "; qrat.write_clause(qrat_clause);

			gman.open_rup_lemma(-rup.num_clauses);
			gman.unit(-(rup.num_clauses - 1));
			//grat_proof.insert(grat_proof.end(), gvar_downwards_propagation_sequence.rbegin(), gvar_downwards_propagation_sequence.rend());
			if (!gvar_downwards_shortcut_sequence.empty()) {
				gman.unit(gvar_downwards_shortcut_sequence.back()); // g := false
				gvar_downwards_shortcut_sequence.pop_back();
			}
			gman.unit(cnf_cert.num_clauses + num_cnf_clauses - 6);  // f2 := false
			gman.unit(cnf_cert.num_clauses + num_cnf_clauses - 2);  // new_out1 := true
			gman.unit(cnf_cert.num_clauses + num_cnf_clauses - 10); // f1 := true
			gman.unit(cnf_cert.num_clauses + num_cnf_clauses - 3);  // out_var := true
			gman.rev_unit_sequence(prop_pos[var]);
			/*if (prop_clause != prop.end()) {
				grat_proof.push_back(prop_clause->second[0]);
			}*/
			gman.unit(eflit_def[get_eflit(var, var_phase)] + 0);
			gman.close_rup_lemma(gvar_definition_conflict_clause.back());

			gman.unit_clause(-rup.num_clauses);

			countermodel_out_var[var] = new_out2;
			
			gvar_definition_conflict_clause.pop_back();

		}

		// QRAT: universally reduce reduced_simple one by one
		for (vector<OldLit>::reverse_iterator rit = reduced_simple.rbegin(); rit != reduced_simple.rend(); rit++) {
			qrat_clause.pop_back();
			qrat << "u " << *rit << " "; qrat.write_clause(qrat_clause);
		}
		
		/* add the clauses that short-circuit the RFAO array to the last partial circuit
		 *
		 * for a given var = abs(lit), we have that
		 *	 ( "|" is logical or, "{}" designates a falsified literal )
		 *
		 * if lit > 0:
		 *	 current_id		: -old_out | new_out
		 *	 current_id + 1 : old_out | {-g} | -new_out
		 * if lit < 0:
		 *	 current_id		: old_out | -new_out
		 *	 current_id + 1 : -old_out | {-g} | new_out
		 *
		 * and regardless (prop_clause[x] propagates 1-x into var)
		 *
		 *			 SHOULDN'T THIS BE CHANGED THOUGH?
		 * 
		 * prop_clause[0] = var | -old_out
		 * prop_clause[1] = -var | old_out
		 *
		 * the new prop_clause will be the resolvent of the old prop_clause and the
		 * appropriate definition. This is formalized below.
		 *
		 */
		GRAT_ClauseID running_grat_id = cnf_cert.num_clauses + num_cnf_clauses - 3*reduced_simple.size() - 12*reduced_merged.size() + 2;
		for (int32_t lit : reduced_simple) {
			int32_t var = abs(lit);
			GRAT_ClauseID delta = (lit > 0);

			prop_pos[var].push_back(running_grat_id + delta);
			prop_neg[var].push_back(running_grat_id + 1 - delta);

			running_grat_id += 3;
		}

		running_grat_id = cnf_cert.num_clauses + num_cnf_clauses - 12*reduced_merged.size();

		// update prop clauses for reduced merged literals
		for (vector<OldVar>::reverse_iterator rit = reduced_merged.rbegin(); rit != reduced_merged.rend(); rit++) {
			OldVar var = *rit;
			//auto prop_clause = prop.find(var);

			gman.unit_clauses({running_grat_id + 1,
							   running_grat_id + 4});

			prop_pos[var].push_back(running_grat_id + 9);
			prop_pos[var].push_back(running_grat_id + 11);

			prop_neg[var].push_back(running_grat_id + 8);
			prop_neg[var].push_back(running_grat_id + 12);

			running_grat_id += 12;
		}

		reduced_lits.clear();
		reduced_simple.clear();
		reduced_merged.clear();
		/* if a clause has been replaced by a g variable, mark that it's deletion
		 * information should not be forwarded to the rup proof */
		if (delinfo)
			no_delete.insert(resolvent);
	} else {
		/* okay, weird shit going on, apparently it can happen that DepQBF
		 * performs dummy reductions and the reduced clause is then equal
		 * to the premise. Therefore, we have to check if this is truly a
		 * resolution step, in which case we proceed as usual, or whether
		 * this is a fake reduction, in which case we re-route the GRAT id. */
		if (parent_right > 0) {
			// if the shadow clause is empty and there were no reductions,
			// we know that there were no merges and both premises are unit
			if (shadcls.empty()) {
				gman.unit_clause(get_grat_id[parent_left]);
				conflict_clause = get_grat_id[parent_right];
				no_delete.insert(parent_left);
				no_delete.insert(parent_right);
			} else {
				// if there were merged literals, we need to distinguish cases
				// based on the pivot in order to propagate everything
				if (!merged_lits.empty()) {
					rup << pivot << " "; rup.write_clause(shadcls);
					qrat << pivot << " "; qrat.write_clause(shadcls);

					gman.open_rup_lemma(-rup.num_clauses);
					gman.unit_sequence(merge_propagation_sequence_left);
					gman.close_rup_lemma(get_grat_id[parent_left]);

					rup.write_clause(shadcls);
					qrat.write_clause(shadcls);

					gman.open_rup_lemma(-rup.num_clauses);
					gman.unit(-(rup.num_clauses - 1));
					gman.unit_sequence(merge_propagation_sequence_right);
					gman.close_rup_lemma(get_grat_id[parent_right]);

					get_grat_id[resolvent] = -rup.num_clauses;

				} else {
					// plain step: extend the run, start one if there is none
					if (run_end == 0) {
						run_base = get_grat_id[parent_left];
					}
					run_rights.push_back(get_grat_id[parent_right]);
					run_pivots.insert(abs(pivot));
					run_end = resolvent;
					// intermediate resolvents live in the spare IDs; the
					// last resolvent of a line is written right away
					if (!is_spare_id(resolvent)) {
						flush_run(resolvent);
					}
				}
			}
		} else {
			get_grat_id[resolvent] = get_grat_id[parent_left];
			last_use_of[parent_left] = last_use_of[resolvent];
			if (shadcls.empty()) {
				conflict_clause = get_grat_id[parent_left];
			}
		}

		if (shadcls.size() <= delinfo) {
			no_delete.insert(resolvent);
		}
	}

	merged_lits.clear();
	shadcls.clear();

	// clear the phases of reduced literals
	for (OldLit lit : reduced_lits) {
		if (lit > 0) {
			phase.erase({resolvent, lit});
		}
	}

	return 0;
}

void ProofTranslator::flush_run(QRP_ClauseID id) {
	vector<NewVar> shadcls = shadow(id);
	rup.write_clause(shadcls);
	qrat.write_clause(shadcls);

	gman.open_rup_lemma(-rup.num_clauses);
	gman.rev_unit_sequence(run_rights);
	gman.close_rup_lemma(run_base);
	get_grat_id[id] = -rup.num_clauses;
	++statistics.num_resolution_lemmas;

	run_end = 0;
	run_base = 0;
	run_rights.clear();
	run_pivots.clear();
}

void ProofTranslator::pack_prop_sequence(OldVar var, bool pos) {

	NewVar out_var = countermodel_out_var[var];

	if (pos) {
		rup.write_clause<NewLit>({var, -out_var});
		gman.open_rup_lemma(-rup.num_clauses);
		// TODO: this insertion is not very neat, because it's not a full vector, same in the else branch
		gman.unit_range(prop_pos[var].begin(), prop_pos[var].end() - 1);
		gman.close_rup_lemma(prop_pos[var].back());

		prop_pos[var].clear();
		prop_pos[var].push_back(-rup.num_clauses);
	} else {
		rup.write_clause<NewLit>({-var, out_var});
		gman.open_rup_lemma(-rup.num_clauses);
		gman.unit_range(prop_neg[var].begin(), prop_neg[var].end() - 1);
		gman.close_rup_lemma(prop_neg[var].back());

		prop_neg[var].clear();
		prop_neg[var].push_back(-rup.num_clauses);
	}
}

/* A gate definition "x <var> <or|and> <lit> ... <lit> 0" (Qute's CEGAR
 * selectors, see project-2027/HANDOVER-qrp2rup-cegar-trace.md). The gate
 * variable must be fresh: not in the formula, not an earlier gate, and in no
 * earlier line of the trace. Its inputs must be formula variables or earlier
 * gates. The gate sits right after the innermost quantifier block of its
 * inputs (transitively through gates) and before the next block, i.e. at the
 * odd depth right of its deepest input (see qdata), as in QLRUP.
 *
 * The gate is written to the certificate (and the AIGER strategy, where it is
 * an internal node): the strategy may read it, and its Tseitin clauses justify
 * the gate's definition lines (record_gate_axiom). A fresh variable defined by
 * a circuit over the formula's variables does not change what the certificate
 * proves. Since the gate is primary in every constraint, it is never reduced,
 * and the strategy reads it only in decision lists of variables to its right,
 * which see all its inputs. */
bool ProofTranslator::define_gate(const string& line) {
	auto error = [&](const string& message) {
		std::cout << "qrp2rup ERROR: " << message << " (offending line shown below)" << std::endl;
		std::cout << line << std::endl;
		return false;
	};
	if (!have_formula) {
		// without it, neither the freshness of the gate nor any initial term
		// can be checked against the formula
		return error("a trace that defines gates needs the formula file");
	}
	OldVar var;
	Gate gate;
	// checked by the first pass
	parse_gate_line(line, var, gate.is_and, gate.inputs);
	if (member(in_formula, var))
		return error("gate variable " + std::to_string(var) + " is not fresh: it is a variable of the formula");
	if (gates.count(var))
		return error("gate variable " + std::to_string(var) + " is not fresh: it is defined twice");
	if (member(seen_in_trace, var))
		return error("gate variable " + std::to_string(var) + " is not fresh: it occurs in an earlier line of the trace");
	uint32_t depth = 0;
	for (OldLit lit : gate.inputs) {
		OldVar input = abs(lit);
		if (!member(in_formula, input) && !gates.count(input))
			return error("input " + std::to_string(input) + " of gate " + std::to_string(var)
					+ " is neither a variable of the formula nor an earlier gate");
		depth = std::max(depth, order.depth(input));
	}
	// right after the block of the deepest input: 2d -> 2d + 1, and a gate
	// input at 2d + 1 stays there
	depth |= 1;
	if ((size_t) var >= var_data.size())
		var_data.resize(var + 1, {0, 0, false, false});
	var_data[var] = {depth, 0, false, true};

	gate.first_clause = num_cnf_clauses + cnf_cert.num_clauses + 1;
	if (gate.is_and)
		circuits.and_gate(var, gate.inputs);
	else
		circuits.or_gate(var, gate.inputs);

	mark(seen_in_trace, var);
	for (OldLit lit : gate.inputs)
		mark(seen_in_trace, abs(lit));
	gates[var] = std::move(gate);
	return true;
}

/* A definition line of a gate, "o <id> 1 <gate> <lit> ... <lit> 0": a term
 * that follows from one Tseitin clause of the gate, i.e. the negations of its
 * literals contain all literals of that clause. For g = OR(l_1..l_k) the
 * clauses are (g, -l_i) and (-g, l_1..l_k), for g = AND(l_1..l_k) they are
 * (-g, l_i) and (g, -l_1..-l_k). The term is stored negated, so the stored
 * clause must contain the Tseitin clause; its RUP lemma is a weakening of
 * that clause of the certificate. The lemma is written even if it equals the
 * clause, so that deleting it never deletes a clause of the certificate.
 * (Definition lines of type 0, clauses, are refused by the first pass.) */
bool ProofTranslator::record_gate_axiom(QRP_ClauseID id, OldVar gate) {

	++statistics.num_core_axioms;

	auto it = gates.find(gate);
	if (it == gates.end()) {
		std::cout << "ERROR: Gate definition line with the id " << id << " refers to " << gate
			<< ", which is not a gate defined earlier" << std::endl;
		return false;
	}
	const Gate& g = it->second;
	vector<OldLit>& clause = clause_database[id];
	// the sign of the gate's own literal in the long clause and in the binary
	// clauses, and the sign of the inputs in the long clause
	OldLit long_gate = g.is_and ? gate : -gate;
	OldLit input_sign = g.is_and ? -1 : 1;

	GRAT_ClauseID tseitin = 0;
	if (has_literal(clause, -long_gate, order)) {
		for (size_t i = 0; i < g.inputs.size(); ++i) {
			if (has_literal(clause, -input_sign * g.inputs[i], order)) {
				tseitin = g.first_clause + i;
				break;
			}
		}
	}
	if (tseitin == 0 && has_literal(clause, long_gate, order)) {
		bool contains_all = true;
		for (OldLit lit : g.inputs) {
			if (!has_literal(clause, input_sign * lit, order)) {
				contains_all = false;
				break;
			}
		}
		if (contains_all) {
			tseitin = g.first_clause + g.inputs.size();
		}
	}
	if (tseitin == 0) {
		std::cout << "ERROR: Gate definition line with the id " << id
			<< " does not follow from a Tseitin clause of gate " << gate << std::endl;
		return false;
	}

	rup.write_clause(clause);
	get_grat_id[id] = -rup.num_clauses;
	gman.open_rup_lemma(-rup.num_clauses);
	gman.close_rup_lemma(tseitin);
	return true;
}

/* Whether all inputs of the gate occur in the matrix clause (a true
 * formula's, which is not sorted and may repeat literals); if so, positions
 * gets the position (from 1) in the clause of each input, in input order. */
bool ProofTranslator::gate_inputs_in_clause(const Gate& gate, const vector<OldLit>& clause,
		vector<size_t>& positions) {
	positions.clear();
	for (OldLit input : gate.inputs) {
		auto it = std::find(clause.begin(), clause.end(), input);
		if (it == clause.end())
			return false;
		positions.push_back(it - clause.begin() + 1);
	}
	return true;
}

/* The GRAT id of the RUP lemma (-s, c_C) for an OR gate s = OR(L) whose
 * inputs L all occur in the matrix clause C (of a true formula), with c_C the
 * Tseitin variable of C. With s true and c_C false, the clauses (c_C, -l) of
 * C's definition make every l in L false (positions: where in C, from 1), and
 * the gate's long clause (-s, L) is falsified. The lemma is written once per
 * gate and clause. clause_start is the GRAT id before C's first clause. */
GRAT_ClauseID ProofTranslator::gate_hit_lemma(OldVar s, size_t clause_idx, GRAT_ClauseID clause_start,
		const vector<size_t>& positions) {
	auto cached = gate_hit_lemmas.find({(QRP_ClauseID) clause_idx, s});
	if (cached != gate_hit_lemmas.end())
		return cached->second;
	const Gate& gate = gates[s];
	rup.write_clause<NewLit>({-s, clause_tseitin_variables[clause_idx]});
	GRAT_ClauseID lemma = -rup.num_clauses;
	gman.open_rup_lemma(lemma);
	for (size_t position : positions)
		gman.unit(clause_start + position);
	gman.close_rup_lemma(gate.first_clause + gate.inputs.size());
	gate_hit_lemmas[{(QRP_ClauseID) clause_idx, s}] = lemma;
	return lemma;
}

bool ProofTranslator::record_axiom(QRP_ClauseID current_id) {

	++statistics.num_core_axioms;

	if (!have_formula) {
		// can't compare with the matrix, but we should check for auxiliary Tseitin variables
		// and record a GRAT ID
		get_grat_id[current_id] = statistics.num_core_axioms;
		for (OldLit lit : clause_database[current_id]) {
			OldVar var = abs(lit);
			if (var > max_var) {
				max_var = var;
			}
		}
		return true;
	}

	if (primary_type == 1) {
		/* Initial term T, careful, it's already negated. Its RUP lemma sets
		 * the Tseitin variable c_C of every matrix clause C true, which
		 * conflicts with the top-level clause (some clause is false). T must
		 * cover every clause that is not tautological: hit it (T and C share
		 * a literal l, then the clause (c_C, -l) is unit), or contain a
		 * positive gate s = OR(L) with L contained in C (Qute's CEGAR
		 * selectors), then the side lemma (-s, c_C) is unit (gate_hit_lemma). */
		//memset(initial_term_chi, 0, qbf_num_vars+1);
		unordered_set<OldLit> initial_term(clause_database[current_id].begin(),
										   clause_database[current_id].end());
		// the positive OR gates of T (negated: -s)
		vector<OldVar> term_gates;
		for (OldLit lit : clause_database[current_id]) {
			auto it = gates.find(-lit);
			if (lit < 0 && it != gates.end() && !it->second.is_and) {
				term_gates.push_back(-lit);
			}
		}
		// the hints of the lemma; side lemmas are written while they are
		// collected, before the lemma itself
		vector<GRAT_ClauseID> hints;
		vector<size_t> positions;
		GRAT_ClauseID current_clause = 0;
		for (size_t clause_idx = 0; clause_idx < matrix.size(); ++clause_idx) {
			vector<OldLit>& clause = matrix[clause_idx];
			if (!tautological[clause_idx]) {
				size_t current_lit = 1;
				for (auto lit : clause) {
					// initial_term is negated, so check for presence of -lit
					if (initial_term.count(-lit)) {
						hints.push_back(current_clause + current_lit);
						break;
					} else {
						++current_lit;
					}
				}
				bool covered = current_lit <= clause.size();
				for (size_t i = 0; !covered && i < term_gates.size(); ++i) {
					if (gate_inputs_in_clause(gates[term_gates[i]], clause, positions)) {
						hints.push_back(gate_hit_lemma(term_gates[i], clause_idx, current_clause, positions));
						covered = true;
					}
				}
				if (!covered) {
					// TODO: implement some incomplete heuristic in order to attempt to recover the satisfying assignment
					// without that, the RUP lemma for this term would be invalid
					std::cout << "ERROR: Non-hitting initial term with the id " << current_id
						<< ": it misses clause " << (clause_idx + 1) << " of the matrix" << std::endl;
					if (verbosity > 1) {
						std::cout << "Unsatisfied clause no. " << (clause_idx + 1) << " is:" << std::endl;
						for (auto lit : clause) {
							std::cout << lit << " ";
						}
						std::cout << std::endl;
					}
					return false;
				}
			}
			current_clause += clause.size() + 1;
		}
		rup.write_clause(clause_database[current_id]);
		get_grat_id[current_id] = -rup.num_clauses;
		gman.open_rup_lemma(-rup.num_clauses);
		gman.unit_sequence(hints);
		gman.close_rup_lemma(num_cnf_clauses);

		// On January 25th 2020, Qute did not record the existential reduction it performed
		// on an initial term in case when further resolutions followed immediately. This
		// led to some proofs being reported invalid since a literal that should have been
		// removed right after model generation remained, and later clashed resulting in
		// an invalid merge. Therefore, we perform a safety reduction here, and in case
		// the reduction is in fact recorded later in the proof, the GRAT id will simply be
		// rerouted.
		
		QRP_ClauseID reduct_id = spare_QRP_IDs[0];
		// translate_resolution_step reads the type of the reduct to decide
		// which literals are primary, so it must be set
		constraint_type[reduct_id] = constraint_type[current_id];

		// resolving with an empty constraint is in fact reduction
		clause_database[reduct_id] = resolve(clause_database[current_id], {}, constraint_type[current_id]);

		if (translate_resolution_step(current_id, 0, reduct_id) != 0) {
			std::cout << "the failed step was the reduction of the initial term with id " << current_id << std::endl;
			return false;
		}

		if (clause_database[reduct_id].size() < clause_database[current_id].size()) {
			unreduced_initial_term[current_id] = clause_database[current_id];
		}
		clause_database[current_id] = clause_database[reduct_id];
		get_grat_id[current_id] = get_grat_id[reduct_id];
		clause_database.erase(reduct_id);
		get_grat_id.erase(reduct_id);
	} else {
		// input clause

		// gates in clauses would need their definitions in the QRAT proof
		for (OldLit lit : clause_database[current_id]) {
			if (gates.count(abs(lit))) {
				std::cout << "ERROR: Input clause with the id " << current_id << " contains the gate "
					<< abs(lit) << " (gates in clauses are not supported)" << std::endl;
				return false;
			}
		}

		/* TODO: figure out how to test for input clause properly
		 * the problems are:
		 *
		 *	 we assume the clauses come in the same order in the QRP as in the QDIMACS
		 */

		while (last_orig_clause_seen < matrix.size() && !setequal(clause_database[current_id], matrix[last_orig_clause_seen])) {
			++last_orig_clause_seen;
		}
		// because clauses in the proof are 1-indexed, not 0-indexed like in the variable matrix;
		// additionally we advance the variable last_orig_clause_seen for the following search
		++last_orig_clause_seen;

		if (last_orig_clause_seen > matrix.size()) {
			// error, input clause is invalid
			std::cout << "ERROR: Input clause with the id " << current_id << " does not occur in the matrix" << std::endl;
			return false;
		}

		get_grat_id[current_id] = last_orig_clause_seen;
		if (clause_database[current_id].empty()) {
			conflict_clause = last_orig_clause_seen;
		}
	}

	return true;
}







/* Verify that the resolvent of c1 and c2 is indeed a resolvent, and collect
 * merged literals from c1 into merged_lits and literals reduced after resolution
 * into reduced_lits. Returns the pivot literal that occurs in c1 if the
 * resolution is OK, otherwise 0.
 *
 * Implementation notes: the clauses c1, c2, resolvent are supposed to be sorted
 * and no translation into unordered_set takes place. 
 */
int32_t ProofTranslator::check_resolution(vector<OldLit>& c1, vector<OldLit>& c2, vector<OldLit>& resolvent, vector<OldLit>& merged_lits, vector<OldLit>& reduced_lits, int primary_type) {
	int32_t pivot = 0;
	uint32_t max_primary_depth = 0;
	int32_t rightmost_primary = 0;
	for (int32_t lit : resolvent) {
		int32_t var = abs(lit);
		qdata q = qinfo(var, primary_type);
		if (q.type == primary_type && q.depth > max_primary_depth) {
			rightmost_primary = var;
			max_primary_depth = q.depth;
		}
	}
	uint32_t min_merged_depth = std::numeric_limits<uint32_t>::max();
	// the queries (literals of c1 and their negations) come in increasing order
	// of variables, but not of literals, which SortedQueryOracle allows
	SortedQueryOracle oracle_c2(c2, order);
	SortedQueryOracle oracle_res(resolvent, order);
	for (int32_t lit : c1) {
		int32_t var = abs(lit);
		qdata q = qinfo(var, primary_type);
		bool is_primary = q.type == primary_type;
		if (oracle_c2.has(-lit)) {
			if (is_primary) {
				if (pivot != 0 && lit != pivot) {
					std::cout << lit << ": duplicate pivot (already have " << pivot << ")\n";
					return 0;
				} else {
					pivot = lit;
				}
			} else {
				/* this step depends on the fact that in the ordering of the literals,
				 * literals on one variable come directly one after the other (are an interval).
				 * If this is violated, a variable may be pushed more than once, which should
				 * theoretically still be OK thanks to phase caching, but better not do it. */
				if (merged_lits.empty() || abs(merged_lits.back()) != var) {
					if (q.depth < min_merged_depth)
						min_merged_depth = q.depth;
					merged_lits.push_back(lit);
					//if (verbosity >= 3)
					//	std::cout << lit << " is merged!\n";
				}
			}
		}
		if (!oracle_res.has(lit)) {
			if (is_primary) {
				if (lit != pivot) {
					std::cout << lit << ": primary reduction in c1\n";
					return 0;
				}
			} else {
				// a secondary variable never has the depth of a primary one, so
				// "<" equals "<=" except for a free variable (depth 0) while no
				// primary literal was seen (max_primary_depth still 0)
				if (q.depth < max_primary_depth) {
					std::cout << "non-trailing reduction in c1: " << lit << " reduced in the presence of " << rightmost_primary << " (claimed pivot " << pivot << ")\n";
					return 0;
				}
				reduced_lits.push_back(lit);
			}
		}
	}

	if (pivot == 0) {
		std::cout << "no pivot\n";
		return 0;
	}

	uint32_t pivot_depth = qinfo(abs(pivot), primary_type).depth;

	if (min_merged_depth < pivot_depth) {
		std::cout << "illegal merge" << std::endl;
		std::cout << "pivot: " << pivot << std::endl;
		std::cout << "illegally merged variables: ";
		for (OldLit lit : merged_lits)
			if (qinfo(abs(lit), primary_type).depth < pivot_depth)
				std::cout << lit << " ";
		std::cout << std::endl;
		return 0;
	}
	//if (verbosity >= 3 && !merged_lits.empty())
	//	std::cout << "pivot for these merges: " << pivot << std::endl;

	/* Since reduced_lits was populated in sorted order, we can use has_literal on it,
	 * to determine if a given literal was already collected for reduction if it's
	 * contained in both c1 and c2. */
	size_t num_reduced_in_c1 = reduced_lits.size();
	SortedQueryOracle oracle_reduced(reduced_lits, order);
	oracle_res.rewind();
	//print_clause(std::cout, reduced_lits);
	for (int32_t lit: c2) {
		if (!oracle_reduced.has(lit)) {
			//std::cout << "reduced_lits does not have " << lit << std::endl;
			if (!oracle_res.has(lit)) {
				//std::cout << "resolvent does not have " << lit << std::endl;
				int32_t var = abs(lit);
				qdata q = qinfo(var, primary_type);
				if (q.type == primary_type) {
					if (lit != -pivot) {
						std::cout << lit << ": primary reduction in c2\n";
						return 0;
					}
				} else {
					if (q.depth < max_primary_depth) {
						std::cout << std::endl << lit << ": non-trailing reduction in c2\n";
						return 0;
					}
					reduced_lits.push_back(lit);
				}
			}
		}
	}
	// reduced_lits is now a sorted run from c1 followed by one from c2; the
	// reduction loops in resolve need all of it sorted (by depth, LiteralOrder)
	std::inplace_merge(reduced_lits.begin(), reduced_lits.begin() + num_reduced_in_c1,
			reduced_lits.end(), order);
	SortedQueryOracle oracle_c1(c1, order);
	oracle_c2.rewind();
	for (int32_t lit: resolvent) {
		if (!oracle_c1.has(lit) && !oracle_c2.has(lit)) {
			std::cout << "introduction of literals into resolvent\n";
			return 0;
		}
	}
	return pivot;
}

// naively computes a sorted resolvent of c1 and c2, discarding all clashing primaries
// and merging all clashing secondaries: the result needs to be checked for validity
vector<OldLit> ProofTranslator::resolve(const vector<OldLit>& c1, const vector<OldLit>& c2, int primary_type) {
	vector<OldLit> resolvent;
	size_t i1 = 0, i2 = 0;

	uint32_t max_primary_depth = 0;
	while (i1 < c1.size() || i2 < c2.size()) {
		if (i1 == c1.size()) {
			OldVar var = abs(c2[i2]);
			qdata q = qinfo(var, primary_type);
			if (q.type == primary_type && max_primary_depth < q.depth) {
				max_primary_depth = q.depth;
			}
			++i2;
		} else if (i2 == c2.size()) {
			OldVar var = abs(c1[i1]);
			qdata q = qinfo(var, primary_type);
			if (q.type == primary_type && max_primary_depth < q.depth) {
				max_primary_depth = q.depth;
			}
			++i1;
		} else {
			OldLit lit1 = c1[i1];
			OldVar var1 = abs(lit1);
			OldLit lit2 = c2[i2];
			OldVar var2 = abs(lit2);
			if (var1 == var2) {
				if (lit1 == lit2) {
					qdata q = qinfo(var1, primary_type);
					if (q.type == primary_type && max_primary_depth < q.depth) {
						max_primary_depth = q.depth;
					}
					++i1;
					++i2;
				} else {
					// even if this is a primary, it's the pivot, so it won't appear in the resolvent
					++i1;
					++i2;
				}
			} else if (order.vars_less(var1, var2)) {
				qdata q = qinfo(var1, primary_type);
				if (q.type == primary_type && max_primary_depth < q.depth) {
					max_primary_depth = q.depth;
				}
				++i1;
			} else {
				qdata q = qinfo(var2, primary_type);
				if (q.type == primary_type && max_primary_depth < q.depth) {
					max_primary_depth = q.depth;
				}
				++i2;
			}
		}
	}

	i1 = i2 = 0;

	// a literal is kept in the resolvent if it is primary, or secondary and left
	// of a primary literal; a clashing secondary is merged, i.e. kept, as well
	auto kept = [&] (OldVar var) {
		qdata q = qinfo(var, primary_type);
		return q.type == primary_type || q.depth < max_primary_depth;
	};

	while (i1 < c1.size() || i2 < c2.size()) {
		if (i1 == c1.size()) {
			OldLit lit = c2[i2];
			OldVar var = abs(lit);
			if (kept(var))
				resolvent.push_back(lit);
			++i2;
		} else if (i2 == c2.size()) {
			OldLit lit = c1[i1];
			OldVar var = abs(lit);
			if (kept(var))
				resolvent.push_back(lit);
			++i1;
		} else {
			OldLit lit1 = c1[i1];
			OldVar var1 = abs(lit1);
			OldLit lit2 = c2[i2];
			OldVar var2 = abs(lit2);
			if (var1 == var2) {
				if (lit1 == lit2) {
					if (kept(var1))
						resolvent.push_back(lit1);
					++i1;
					++i2;
				} else {
					if (qinfo(var1, primary_type).type == primary_type) {
						++i1;
						++i2;
					} else {
						if (lit1 < lit2) {
							// same variable: in the literal order, the negative literal comes first
							if (qinfo(var1, primary_type).depth < max_primary_depth) {
								// only push secondary clashing literals
								resolvent.push_back(lit1);
							}
							++i1;
						} else {
							if (qinfo(var2, primary_type).depth < max_primary_depth) {
								// only push secondary clashing literals
								resolvent.push_back(lit2);
							}
							++i2;
						}
					}
				}
			} else if (order.vars_less(var1, var2)) {
				if (kept(var1))
					resolvent.push_back(lit1);
				++i1;
			} else {
				if (kept(var2))
					resolvent.push_back(lit2);
				++i2;
			}

		}
	}
	/* for (OldLit l : resolvent) {
		std::cout << l << " ";
	}
	std::cout << std::endl; */
	return resolvent;
}

/* Check that the given reduction step is sound, returns 1 on success, otherwise
 * the following error codes:
 *	 0: reduction on primary literal
 *	-1: reduction on non-trailing secondary literal
 *	-2: introduction of literal not from premise
 * (translate_resolution_step adds -3: the conclusion of a solver's reduction of
 * an initial term misses a literal of the preventive reduct)
 */
int32_t ProofTranslator::check_reduction(vector<OldLit>& premise, vector<OldLit>& conclusion, vector<OldLit>& reduced_lits, int primary_type) {
	uint32_t max_primary_depth = 0;
	for (int32_t lit : conclusion) {
		qdata q = qinfo(abs(lit), primary_type);
		if (q.type == primary_type && q.depth > max_primary_depth) {
			max_primary_depth = q.depth;
		}
	}
	for (int32_t lit : premise) {
		if (!has_literal(conclusion, lit, order)) {
			qdata q = qinfo(abs(lit), primary_type);
			if (q.type == primary_type) {
				return 0;
			} else if (q.depth < max_primary_depth) {
				// "<", not "<=": see the same check in check_resolution
				return -1;
			}
			reduced_lits.push_back(lit);
		}
	}
	for (int32_t lit : conclusion) {
		if (!has_literal(premise, lit, order)) {
			return -2;
		}
	}
	return 1;
}

/* Splits the reduced literals into those that are not merged and those that are merged.
 * For the merged ones, it is assumed that always both literals are reduced at once,
 * therefore the positive literal is present, and only the positive literal is recorded. */
void ProofTranslator::split_reduction_step(QRP_ClauseID id, vector<OldLit>& reduced_lits, vector<OldLit>& reduced_simple, vector<OldLit>& reduced_merged) {
	for (int32_t lit : reduced_lits) {
		if (std::abs(get_phase(id, lit)) != CONST_TRUE) {
			if (lit > 0) {
				reduced_merged.push_back(lit);
			}
		} else {
			reduced_simple.push_back(lit);
		}
	}
}

vector<NewVar> ProofTranslator::shadow(QRP_ClauseID id) {
	if (verbosity >= 3 && !merged_vars_in[id].empty()) {
		std::cout << "Shadow clause for step " << id << ":";
	}
	vector<NewVar> shadcls;
	for (int32_t lit : clause_database[id]) {
		int64_t ef_lit = get_eflit(lit, get_phase(id, lit));
		if (ef_lit == lit || lit > 0) {
			shadcls.push_back(ef_lit);
			if (verbosity >= 3 && !merged_vars_in[id].empty()) {
				std::cout << " " << ef_lit << "(" << lit << ")";
			}
		}
	}
	if (verbosity >= 3 && !merged_vars_in[id].empty())
		std::cout << std::endl;
	
	return shadcls;
}






// #################################
// PHASE FUNCTIONS AND CO
// #################################

NewVar ProofTranslator::get_phase(QRP_ClauseID id, OldLit lit) {
	unordered_map<ClauseVarPair, NewVar>::iterator it = phase.find({id, abs(lit)});
	if (it != phase.end()) {
		return it->second;
	}
	return lit > 0 ? CONST_TRUE : CONST_FALSE;
}

NewVar ProofTranslator::get_eflit(OldLit lit, NewVar phi) {
	OldVar var = abs(lit);
	unordered_map<VarPhasePair, NewVar>::iterator it = eflit.find({var, phi});
	if (it != eflit.end()) {
		return it->second;
	}
	return lit;
}

NewVar ProofTranslator::update_phase(OldLit pivot, NewVar phase_left, NewVar phase_right) {
	// pivot is the literal as it appears in the left parent
	// always phase_left != phase_right
	NewVar phi = get_fresh_variable();
	// calculate the correct dependencies for the new variable
	vector<NewVar> deps {abs(pivot)};
	if (phase_left != CONST_TRUE && phase_left != CONST_FALSE) {
		deps.push_back(phase_left);
	}
	if (phase_right != CONST_TRUE && phase_right != CONST_FALSE) {
		deps.push_back(phase_right);
	}
	qrat << "e " << phi << " ";
	for (NewVar d : deps) {
		qrat << d << " ";
	}
	qrat << " 0" << std::endl;
	// phi = (pivot ? phase_right : phase_left); each half of the definition
	// has one clause if its value is constant, two otherwise (ite_gate)
	bool left_constant = phase_left == CONST_TRUE || phase_left == CONST_FALSE;
	phase_def[{pivot, phi}] = num_cnf_clauses + cnf_cert.num_clauses + 1;
	phase_def[{-pivot, phi}] = num_cnf_clauses + cnf_cert.num_clauses + (left_constant ? 2 : 3);
	circuits.ite_gate(phi, pivot, phase_left, phase_right);
	// the same clauses in QRAT
	auto qrat_half = [&](OldLit selector, NewLit value) {
		if (value == CONST_TRUE) {
			qrat.write_clause<NewLit>({ phi, selector});
		} else if (value == CONST_FALSE) {
			qrat.write_clause<NewLit>({-phi, selector});
		} else {
			qrat.write_clause<NewLit>({ phi, selector, -value});
			qrat.write_clause<NewLit>({-phi, selector,  value});
		}
	};
	qrat_half( pivot, phase_left);
	qrat_half(-pivot, phase_right);
	phase_cache.insert({{pivot, phase_left, phase_right}, phi});
	/* if (phase_left == -phase_right) {
		phase_cache.insert({{-pivot, phase_left, phase_right}, -phi});
	} */
	return phi;
}

NewVar ProofTranslator::make_eflit(OldVar var, NewVar phase_var) {
	NewVar new_eflit = get_fresh_variable();
	eflit_def[new_eflit] = num_cnf_clauses + cnf_cert.num_clauses + 1;
	circuits.equiv_gate(new_eflit, var, phase_var);
	qrat << "e " << new_eflit << " " << var << " " << phase_var << " 0" << std::endl;
	qrat.write_clause<NewLit>({-new_eflit, -var,  phase_var});
	qrat.write_clause<NewLit>({-new_eflit,	var, -phase_var});
	qrat.write_clause<NewLit>({ new_eflit,	var,  phase_var});
	qrat.write_clause<NewLit>({ new_eflit, -var, -phase_var});
	//cert.write_clause<NewLit>({-new_eflit, -var,  phase_var});
	//cert.write_clause<NewLit>({-new_eflit,	var, -phase_var});
	//cert.write_clause<NewLit>({ new_eflit,	var,  phase_var});
	//cert.write_clause<NewLit>({ new_eflit, -var, -phase_var});
	return new_eflit;
}


// #################
//		  IO
// #################

/* The AIGER interface: every variable of the formula (prefix, and free
 * variables of a QDIMACS matrix, which are outermost existentials; not the
 * gate variables of a QCIR formula, whose matrix is not read), ordered by
 * depth and then number. The strategy is for the player who is not primary
 * (the universal player of a false formula, the existential player of a true
 * one): its variables are the outputs, the primary player's the inputs. */
void ProofTranslator::set_aiger_interface() {
	vector<OldVar> vars;
	for (OldVar v = 1; v <= formula_max_var; ++v)
		if (member(in_formula, v))
			vars.push_back(v);
	std::sort(vars.begin(), vars.end(), [this](OldVar x, OldVar y) { return order.vars_less(x, y); });
	vector<int32_t> inputs, outputs;
	for (OldVar v : vars)
		(qinfo(v, primary_type).type == primary_type ? inputs : outputs).push_back(v);
	// the gates defined in the trace are internal nodes of the strategy
	vector<int32_t> internal;
	for (const auto& entry : gates)
		internal.push_back(entry.first);
	aig->set_interface(inputs, outputs, formula_max_var, internal);
}

/* What the AIGER strategy writes for each output: the smallest of the
 * constant false, a definition from the matrix, and the decision list, all
 * counted as written (no folding of constants: that is left to AIG tools).
 *
 * The constant false: a decision list that only sets its variable false
 * (none of its entries is in aig_list_not_false) computes the constant false
 * in the AIG, since the list's open tail is false. Writing the constant
 * instead is the same strategy; it is done for every formula.
 *
 * Definitions from the matrix, for a true QDIMACS formula. Let v be an
 * existential variable and p one of its literals, and let (p | R_1), ...,
 * (p | R_k) be the clauses that contain p. Then
 *     p := OR_j AND(-R_j)
 * is the least value of p that these clauses allow. Replacing v's decision
 * list by this definition keeps the strategy winning, provided that no
 * decision list that stays in the strategy reads v (below). Starting from
 * the decision lists, which win, the definitions are put in one variable at
 * a time, each after the definitions it reads; this needs the definitions to
 * be acyclic, and every R_j quantified no deeper than v (so that v reads
 * only what it may see). In one such step, let every other variable that
 * reads v still read the value v had before (its decision list). In any play
 * of the winning strategy the matrix is satisfied, so p is true whenever
 * some R_j is all false; making p false everywhere else satisfies every
 * (p | R_j) through R_j and every clause with -p through -p, and no other
 * variable changes its value. The old value of v is read only by decision
 * lists: by none that stays, and by those of variables defined in later
 * steps, which disappear in their step (definitions defined in earlier steps
 * do not read v). So in the end nothing reads it.
 *
 * Without that proviso the step fails: the other decision lists are
 * functions of v that win on the plays of the strategy they come from, not
 * on plays where v has another value. In Ey Au Ez . (z | u) & (z | -u) with
 * the strategy y := 1, z := y, the definition y := false (no clause contains
 * y) makes z lose.
 *
 * What a decision list reads (track_list_reads): the entries made in a
 * reduction step read the existential variables of the conclusion (through
 * the shadow clause and effective literals), and through phases the pivots,
 * i.e. universal variables and gates. Of the gates, only their existential inputs matter, which a
 * definition may only have if no decision list stays (none in Qute's CEGAR
 * selectors). This over-approximates what the lists read: a definition is
 * then dropped when it might be read. After the greedy choice below, the
 * definitions that a remaining decision list reads are dropped, until none
 * is (dropping one keeps its decision list, which may read others).
 *
 * Cycles: a constant reads nothing, and a decision list reads only
 * variables quantified to the left of its variable (the literals that stay
 * in a term reduced to it), so a cycle can only run through definitions
 * within one quantifier block. A definition is not taken if the variables of
 * its block that it reads reach its variable through definitions already
 * taken. (AIGERCircuit::close_circuit also fails on any cycle.)
 *
 * The choice of definitions is greedy (see the orders below), counting the
 * saving of a definition as the number of entries of v's decision list
 * (rfao_array_length) minus the number of literals of the definition; for
 * each variable the cheaper polarity first, the other one if the cheaper one
 * closes a cycle; only definitions that save something. Variables never
 * reduced have no decision list: they are constant false already.
 *
 * The CNF certificate and the proofs are not affected: they keep the
 * decision lists, which they need. */
void ProofTranslator::choose_aiger_outputs() {
	// the constants: reduced variables of the strategy's player whose
	// decision list only sets false
	uint64_t num_constants = 0;
	unordered_set<OldVar> constant;
	for (const auto& entry : rfao_array_length) {
		OldVar v = entry.first;
		if (v > formula_max_var || qinfo(v, primary_type).type == primary_type)
			continue;
		if (!aig_list_not_false.count(v)) {
			aig->define_output(v, true, {});
			constant.insert(v);
			++num_constants;
		}
	}
	if (!(have_formula && primary_type == 1)) {
		if (verbosity >= 1)
			std::cout << "AIGER strategy: " << num_constants << " of " << rfao_array_length.size()
				<< " reduced variables constant false" << std::endl;
		return;
	}

	// clause indices by literal, over the clauses that are not tautological,
	// with duplicate literals removed
	vector<vector<OldLit>> clauses;
	unordered_map<OldLit, vector<size_t>> occurrences;
	for (size_t i = 0; i < matrix.size(); ++i) {
		if (i < tautological.size() && tautological[i])
			continue;
		vector<OldLit> c = matrix[i];
		std::sort(c.begin(), c.end());
		c.erase(std::unique(c.begin(), c.end()), c.end());
		for (OldLit l : c)
			occurrences[l].push_back(clauses.size());
		clauses.push_back(std::move(c));
	}

	struct Candidate {
		OldVar var;
		bool positive;    // which literal p is defined
		uint64_t cost;    // number of literals of the definition
		uint64_t entries; // of the decision list
	};
	auto depth = [this](OldVar v) { return qinfo(v, primary_type).depth; };
	// the candidate for literal p, if it is admissible
	auto candidate = [&](OldLit p, uint64_t entries, Candidate& cand) {
		OldVar v = abs(p);
		uint64_t cost = 0;
		auto it = occurrences.find(p);
		if (it != occurrences.end()) {
			for (size_t ci : it->second) {
				for (OldLit l : clauses[ci]) {
					if (l == p)
						continue;
					if (depth(abs(l)) > depth(v))
						return false;
					++cost;
				}
			}
		}
		cand = {v, p > 0, cost, entries};
		return true;
	};

	vector<Candidate> candidates;
	for (const auto& entry : rfao_array_length) {
		OldVar v = entry.first;
		if (v > formula_max_var || qinfo(v, primary_type).type == primary_type || constant.count(v))
			continue;
		Candidate pos, neg;
		bool has_pos = candidate(v, entry.second, pos), has_neg = candidate(-v, entry.second, neg);
		if (has_pos && pos.cost < pos.entries)
			candidates.push_back(pos);
		if (has_neg && neg.cost < neg.entries)
			candidates.push_back(neg);
	}
	// the variables of its own block that a candidate reads (only through
	// definitions of these can a cycle run)
	auto same_block_reads = [&](const Candidate& c) {
		OldLit p = c.positive ? c.var : -c.var;
		vector<OldVar> same_block;
		auto it = occurrences.find(p);
		if (it != occurrences.end())
			for (size_t ci : it->second)
				for (OldLit l : clauses[ci])
					if (l != p && depth(abs(l)) == depth(c.var))
						same_block.push_back(abs(l));
		return same_block;
	};

	/* The greedy choice in the order of the candidates: a candidate is
	 * accepted unless its variable already has a definition or it would
	 * close a cycle. Returns the accepted polarities and the saving. */
	auto greedy = [&](const vector<Candidate>& order, unordered_map<OldVar, bool>& chosen,
			unordered_map<OldVar, uint64_t>& gain) {
		unordered_map<OldVar, vector<OldVar>> reads;
		unordered_map<OldVar, uint64_t> visited;
		uint64_t stamp = 0;
		// whether target is among from or reachable from it through
		// accepted definitions
		auto reaches = [&](const vector<OldVar>& from, OldVar target) {
			++stamp;
			vector<OldVar> stack(from.begin(), from.end());
			while (!stack.empty()) {
				OldVar u = stack.back();
				stack.pop_back();
				if (u == target)
					return true;
				auto r = reads.find(u);
				if (r == reads.end() || visited[u] == stamp)
					continue;
				visited[u] = stamp;
				stack.insert(stack.end(), r->second.begin(), r->second.end());
			}
			return false;
		};
		uint64_t saved = 0;
		for (const Candidate& c : order) {
			if (chosen.count(c.var))
				continue;
			vector<OldVar> same_block = same_block_reads(c);
			if (reaches(same_block, c.var))
				continue;
			chosen[c.var] = c.positive;
			gain[c.var] = c.entries - c.cost;
			reads[c.var] = std::move(same_block);
			saved += c.entries - c.cost;
		}
		return saved;
	};

	/* The order matters: in a Tseitin encoding a cheap definition can point
	 * up the circuit (a gate input defined from the gate) and block the
	 * definitions down the circuit. Three orders are tried, the one that
	 * saves most wins: largest saving first, and by variable number, down
	 * and up (circuit encodings usually number gates in topological
	 * order); for a variable, always the cheaper polarity first. */
	auto cheaper = [](const Candidate& a, const Candidate& b) {
		if (a.cost != b.cost) return a.cost < b.cost;
		return a.positive > b.positive;
	};
	vector<std::function<bool(const Candidate&, const Candidate&)>> orders = {
		[&](const Candidate& a, const Candidate& b) {
			uint64_t sa = a.entries - a.cost, sb = b.entries - b.cost;
			if (sa != sb) return sa > sb;
			if (a.var != b.var) return a.var > b.var;
			return cheaper(a, b);
		},
		[&](const Candidate& a, const Candidate& b) {
			if (a.var != b.var) return a.var > b.var;
			return cheaper(a, b);
		},
		[&](const Candidate& a, const Candidate& b) {
			if (a.var != b.var) return a.var < b.var;
			return cheaper(a, b);
		},
	};
	// the existential inputs of gates, which decision lists may read through
	// phases (see above)
	vector<OldVar> gate_inputs;
	for (const auto& entry : gates)
		for (OldLit l : entry.second.inputs)
			if (!gates.count(abs(l)) && qinfo(abs(l), primary_type).type != primary_type)
				gate_inputs.push_back(abs(l));
	/* Drops the chosen definitions that a decision list staying in the
	 * strategy may read, until there are none (see above); counts them in
	 * dropped and returns the saving of the others. */
	auto drop_read = [&](unordered_map<OldVar, bool>& chosen, unordered_map<OldVar, uint64_t>& gain,
			uint64_t& dropped) {
		// whether x keeps its decision list
		auto listed = [&](OldVar x) {
			return !constant.count(x) && !chosen.count(x);
		};
		bool changed = true;
		while (changed) {
			changed = false;
			vector<bool> read;
			bool any_list = false;
			for (size_t i = 0; i < reduction_reduced.size(); ++i) {
				if (std::any_of(reduction_reduced[i].begin(), reduction_reduced[i].end(), listed)) {
					any_list = true;
					for (OldVar w : reduction_reads[i])
						mark(read, w);
				}
			}
			if (any_list)
				for (OldVar w : gate_inputs)
					mark(read, w);
			for (auto it = chosen.begin(); it != chosen.end();) {
				if (member(read, it->first)) {
					gain.erase(it->first);
					it = chosen.erase(it);
					++dropped;
					changed = true;
				} else {
					++it;
				}
			}
		}
		uint64_t s = 0;
		for (const auto& entry : gain)
			s += entry.second;
		return s;
	};

	unordered_map<OldVar, bool> chosen_polarity;
	uint64_t saved = 0, num_dropped = 0;
	for (auto& less : orders) {
		std::sort(candidates.begin(), candidates.end(), less);
		unordered_map<OldVar, bool> chosen;
		unordered_map<OldVar, uint64_t> gain;
		greedy(candidates, chosen, gain);
		uint64_t dropped = 0;
		uint64_t s = drop_read(chosen, gain, dropped);
		if (s > saved) {
			saved = s;
			num_dropped = dropped;
			chosen_polarity.swap(chosen);
		}
	}

	// write the definitions, in variable order (any order would do)
	vector<OldVar> defined_vars;
	for (const auto& entry : chosen_polarity)
		defined_vars.push_back(entry.first);
	std::sort(defined_vars.begin(), defined_vars.end());
	for (OldVar v : defined_vars) {
		bool positive = chosen_polarity[v];
		OldLit p = positive ? v : -v;
		vector<vector<OldLit>> terms;
		auto it = occurrences.find(p);
		if (it != occurrences.end()) {
			for (size_t ci : it->second) {
				terms.push_back({});
				for (OldLit l : clauses[ci])
					if (l != p)
						terms.back().push_back(-l);
			}
		}
		aig->define_output(v, positive, terms);
	}

	if (verbosity >= 1) {
		std::cout << "AIGER strategy: " << num_constants << " of " << rfao_array_length.size()
			<< " reduced variables constant false, " << defined_vars.size()
			<< " defined by the matrix (about " << saved
			<< " decision-list entries saved; " << num_dropped
			<< " more definitions dropped: a decision list reads them)" << std::endl;
	}
}
