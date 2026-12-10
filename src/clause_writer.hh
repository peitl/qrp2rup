#ifndef _CLAUSE_WRITER_H_
#define _CLAUSE_WRITER_H_

#include <fstream>
#include <vector>
#include <string>

#include "types.hh"

using std::vector;
using std::ofstream;
using std::string;

class ClauseWriter {
	public:
	ofstream ofs; // clauses written to this file output stream
	ClauseCNT num_clauses; // total number of clauses written by this writer
	/* A disabled writer opens no file and writes nothing, but still counts the
	 * clauses, so that IDs derived from num_clauses (GRAT) stay the same.
	 * Note: in a chain w << a << b, only the first << is checked; the rest go
	 * to ofs, which is not open when disabled, so they are dropped as well. */
	const bool enabled;

	ClauseWriter(const string& filename, bool enabled = true) : num_clauses(0), enabled(enabled) {
		if (enabled) {
			ofs.open(filename);
		}
	}
	template <typename T> std::ostream& operator<<(const T& t) {
		if (enabled) {
			ofs << t;
		}
		return ofs;
	};

	template <typename T> void write_clause(const vector<T>& clause);

	/* Several variants of the following functionality:
	 * Define a new variable as equivalent to a given clause or term by printing the required Tseitin clauses into the output stream.
	 * Records the number of clauses created. */
	//template <typename T> void define_variable_clause(NewVar new_var, typename vector<T>::const_iterator begin, typename vector<T>::const_iterator end);
	//template <typename T> void define_variable_term  (NewVar new_var, typename vector<T>::const_iterator begin, typename vector<T>::const_iterator end);
	//template <typename T> void define_variable_clause(NewVar new_var, typename vector<T>::const_reverse_iterator begin, typename vector<T>::const_reverse_iterator end);
	//template <typename T> void define_variable_term  (NewVar new_var, typename vector<T>::const_reverse_iterator begin, typename vector<T>::const_reverse_iterator end);
	//template <typename T> void define_variable_clause(NewVar new_var, const std::vector<T>& clause);
	//template <typename T> void define_variable_term  (NewVar new_var, const std::vector<T>& clause);
};

#endif
