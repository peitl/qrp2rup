#ifndef _SORTED_QUERY_ORACLE_H_
#define _SORTED_QUERY_ORACLE_H_

#include "types.hh"

#include <vector>
#include <algorithm>
#include <cassert>
#include <climits>

using std::vector;


/* The order of the literals in a clause: by the quantifier depth of their
 * variable (outermost first), then by variable, then negative before positive.
 * Sorting by depth first puts the literals of a clause in prefix order also
 * when the variables are not numbered in prefix order, which code that
 * processes literals right to left relies on (the QRAT reduction loops in
 * translate_resolution_step). All literals of a variable are adjacent.
 *
 * Depths are those of ProofTranslator::qinfo: 2d for variables of the d-th
 * prefix block (see qdata), odd depths between blocks for gates defined in
 * the trace; for the others 0 (free variables of QDIMACS input) or
 * UINT_MAX (Tseitin variables of QCIR traces). The order refers to the
 * translator's data, which must be read before any clause is sorted. */
class LiteralOrder {
	const vector<qdata>& var_data;
	const bool& undeclared_are_free;

	public:
	LiteralOrder(const vector<qdata>& var_data, const bool& undeclared_are_free) :
		var_data(var_data), undeclared_are_free(undeclared_are_free) {}

	inline uint32_t depth(OldVar var) const {
		if ((size_t) var < var_data.size() && (var_data[var].declared || var_data[var].gate)) {
			return var_data[var].depth;
		}
		return undeclared_are_free ? 0 : UINT_MAX;
	}

	// variables by depth, then by number
	inline bool vars_less(OldVar x, OldVar y) const {
		uint32_t dx = depth(x), dy = depth(y);
		return dx < dy || (dx == dy && x < y);
	}

	// the order of literals in clauses
	inline bool operator() (OldLit x, OldLit y) const {
		return vars_less(abs(x), abs(y)) || (abs(x) == abs(y) && x < y);
	}

	// a coarser order, which only compares the variables of the literals
	inline bool weak(OldLit x, OldLit y) const {
		return vars_less(abs(x), abs(y));
	}
};

inline void sort_and_remove_duplicate_literals(vector<OldLit>& clause, const LiteralOrder& order) {
	// sort and remove duplicate literals
	sort(clause.begin(), clause.end(), order);
	clause.resize(
			std::distance(
				clause.begin(),
				std::unique(
					clause.begin(),
					clause.end())
				)
			);
}

// assumes both vectors are sorted by sort_and_remove_duplicate_literals (same order)
inline bool setequal(const vector<OldLit>& c1, const vector<OldLit>& c2) {
	if (c1.size() != c2.size())
		return false;
	for (size_t i = 0; i < c1.size(); ++i)
		if (c1[i] != c2[i])
			return false;
	return true;
}

// assumes clause is sorted by order
inline bool has_literal(vector<int32_t>& clause, int32_t literal, const LiteralOrder& order) {
    std::vector<int32_t>::iterator it = std::lower_bound(clause.begin(), clause.end(), literal, order);
    while (it != clause.end() && !order(literal, *it)) {
        if (literal == *it)
            return true;
        it++;
    }
    return false;
}

/* Answers membership queries of literals in data. data has to be sorted by
 * order, and the queries must come in increasing order of their variables
 * (literals are compared by order.weak, so the sign of consecutive queries on
 * one variable does not matter). A query out of order would be answered
 * "absent" without notice; builds without NDEBUG assert the order. */
class SortedQueryOracle {
    std::vector<int32_t>& data;
    size_t next, end;
    const LiteralOrder& order;
    int32_t last_query = 0; // 0: no query since construction or rewind

    public:
    SortedQueryOracle (std::vector<int32_t>& data, const LiteralOrder& order) : data(data), next(0), end(data.size()), order(order) {}

    inline bool done() {
        return next == end;
    }

    bool has(int32_t query) {
        assert(last_query == 0 || !order.weak(query, last_query));
        last_query = query;
        while (!done() && order.weak(data[next], query)) {
            next++;
        }
        size_t tmp = next;
        while (tmp != end && !order.weak(query, data[tmp])) {
            if (data[tmp] == query)
                return true;
            tmp++;
        }
        /*if (tmp != end)
            std::cerr << "witness of not having " << query << " is " << data[tmp] << std::endl;
        else
            std::cerr << "witness of not having " << query << " is end\n";*/
        return false;
    }

    inline void rewind() {
        next = 0;
        last_query = 0;
    }
};

#endif
