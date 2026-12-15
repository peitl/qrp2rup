# Shared code of the regression scripts; source it, do not run it.
#
# Tool paths can be overridden from the environment:
#   QRP2RUP     (default: the qrp2rup binary in the repository root)
#   DRATTRIM    (default: drat-trim)
#   CADICAL     (default: cadical)
#   GRATCHK     (default: gratchk)
#   DQRATCHECK  (default: dqrat-check; the dqrat check is skipped if not found)
#   AIGTOAIG    (default: aigtoaig; the aig check is skipped if not found)
#   PYTHON      (default: python3, for aagcheck.py)
#   TIMEOUT     (default: 60, seconds per tool call)
#   DQRAT=0     skip the dqrat check
#   AIG=0       skip the aig check (and run qrp2rup without -a)

REGRESSION_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
QRP2RUP="${QRP2RUP:-$REGRESSION_DIR/../qrp2rup}"
DRATTRIM="${DRATTRIM:-drat-trim}"
CADICAL="${CADICAL:-cadical}"
GRATCHK="${GRATCHK:-gratchk}"
DQRATCHECK="${DQRATCHECK:-dqrat-check}"
AIGTOAIG="${AIGTOAIG:-aigtoaig}"
PYTHON="${PYTHON:-python3}"
TIMEOUT="${TIMEOUT:-60}"

# Exit codes of check-one.sh, also used for the first failed check below.
# Distinct codes let qbfdd.py keep the kind of failure while minimizing.
FAIL_EXIT=1     # qrp2rup failed or did not print OK
FAIL_HEADER=2   # problem line of the combined CNF
FAIL_RUP=3      # drat-trim does not verify the RUP proof
FAIL_CERT=4     # strategy CNF unsatisfiable
FAIL_DQRAT=5    # dqrat-check does not verify the DQRAT proof, or a true formula has one
FAIL_TIMEOUT=6  # a tool ran out of time (TIMEOUT); says nothing about qrp2rup
FAIL_GRAT=7     # gratchk does not verify the GRAT hints
FAIL_AIG=8      # the AIGER strategy is malformed or does not win
FAIL_TOOL=125   # a tool is missing or failed, e.g. repair_header (not a qrp2rup failure)

# require_tools TOOL...: exits with FAIL_TOOL if a tool cannot be found
require_tools() {
	local tool
	for tool in "$@"; do
		if ! command -v "$tool" > /dev/null; then
			echo "ERROR: cannot find $tool" >&2
			exit $FAIL_TOOL
		fi
	done
}

# sets HAVE_DQRAT to 1 if dqrat-check is available and not switched off with
# DQRAT=0, else to 0 (with a note)
detect_dqrat() {
	HAVE_DQRAT=1
	if [[ "$DQRAT" == 0 ]]; then
		HAVE_DQRAT=0
		echo "NOTE: DQRAT=0, skipping the dqrat check"
	elif ! command -v "$DQRATCHECK" > /dev/null; then
		HAVE_DQRAT=0
		echo "NOTE: $DQRATCHECK not found, skipping the dqrat check"
	fi
}

# sets HAVE_AIG to 1 if aigtoaig and python are available and the check is
# not switched off with AIG=0, else to 0 (with a note)
detect_aig() {
	HAVE_AIG=1
	if [[ "$AIG" == 0 ]]; then
		HAVE_AIG=0
		echo "NOTE: AIG=0, skipping the aig check"
	elif ! command -v "$AIGTOAIG" > /dev/null || ! command -v "$PYTHON" > /dev/null; then
		HAVE_AIG=0
		echo "NOTE: $AIGTOAIG or $PYTHON not found, skipping the aig check"
	fi
}

# repair_header CNF OUT: writes CNF with all problem lines replaced by one
# correct problem line, so that the rup check does not depend on the header
# check. Reads CNF twice (count, then copy), so that memory does not grow with
# its size (the sweep's CNFs reach several GB). Returns nonzero if awk fails.
repair_header() {
	awk '
		NR == FNR {
			if (/^c/ || /^p/ || NF == 0) next
			nclauses++
			for (i = 1; i <= NF; i++) { v = ($i < 0 ? -$i : $i); if (v > maxvar) maxvar = v }
			next
		}
		!header { print "p cnf " maxvar + 0 " " nclauses + 0; header = 1 }
		/^c/ || /^p/ || NF == 0 { next }
		{ print }
		END { if (!header) print "p cnf " maxvar + 0 " " nclauses + 0 }' "$1" "$1" > "$2"
}

# bind_free QDIMACS OUT: returns 1 and writes nothing if every variable of the
# matrix is in the prefix; otherwise writes QDIMACS with its free variables
# bound in an outermost existential block (added to the first block if that
# is existential, else in front of it) and returns 0. qrp2rup treats free
# variables as outermost existentials (B18), but dqrat-check refuses them.
bind_free() {
	awk -v out="$2" '
		/^c/ { next }
		/^p/ { header = $0; next }
		/^[ae] / {
			nblocks++
			type[nblocks] = $1
			vars[nblocks] = ""
			for (i = 2; i < NF; i++) { bound[$i] = 1; vars[nblocks] = vars[nblocks] " " $i }
			next
		}
		NF > 0 {
			nclauses++
			lines[nclauses] = $0
			for (i = 1; i <= NF; i++) {
				v = ($i < 0 ? -$i : $i)
				if (v != 0 && !(v in bound) && !(v in seen)) { seen[v] = 1; free = free " " v }
			}
		}
		END {
			if (free == "") exit 1
			print header > out
			if (nblocks > 0 && type[1] == "e") { vars[1] = free vars[1] }
			else print "e" free " 0" > out
			for (b = 1; b <= nblocks; b++) print type[b] vars[b] " 0" > out
			for (i = 1; i <= nclauses; i++) print lines[i] > out
		}' "$1"
}

# check_header CNF: prints nothing and returns 0 if the header is fine,
# otherwise prints the problem
check_header() {
	awk '
		/^c/ { next }
		/^p/ {
			np++
			if (NR != 1) { msg = msg sep "problem line on line " NR; sep = "; "; bad = 1 }
			if (np == 1) declared = $4
			next
		}
		NF > 0 { nclauses++ }
		END {
			if (np != 1) { msg = msg sep np " problem lines"; sep = "; "; bad = 1 }
			if (declared != nclauses) { msg = msg sep "header says " declared " clauses, file has " nclauses; bad = 1 }
			if (bad) print msg
			exit bad
		}' "$1"
}

# check_translation DIR TRACE VALUE [FORMULA]
#
# Runs qrp2rup on TRACE (with FORMULA if given: QDIMACS, or QCIR if it ends
# in .qcir) and checks its outputs; logs go to DIR. VALUE is the truth value of the formula (true or false). Sets:
#   code        exit code of qrp2rup
#   ok          1 if qrp2rup printed OK, else 0
#   problems    array of messages, empty if every check succeeded
#   first_fail  FAIL_* code of the first failed check, 0 if none; a check
#               whose tool runs out of time fails with FAIL_TIMEOUT
# The checks:
#   exit    qrp2rup exits 0 and prints OK
#   header  the combined CNF <trace>.cnf has exactly one problem line, on line 1,
#           and its clause count matches the number of clauses in the file
#   rup     drat-trim verifies <trace>.rup against the combined CNF (with its
#           header repaired, so that this check is independent of the previous),
#           i.e. the combined CNF (formula + strategy) is unsatisfiable: the
#           strategy wins
#   grat    gratchk verifies the GRAT hints <trace>.grat for the RUP proof
#           (against the same repaired combined CNF)
#           If the header repair itself fails, rup and grat are skipped and
#           the failure is reported as "header: repair_header failed", with
#           FAIL_TOOL
#   cert    the strategy CNF <trace>.cert on its own is satisfiable (sanity check
#           against a vacuous, inconsistent strategy); for a QCIR formula, the
#           strategy CNF conjoined with the Tseitin encoding of the formula's
#           gates is satisfiable (the strategy must not contradict the gate
#           definitions, B22)
#   dqrat   for false formulas given as a QDIMACS formula file only, and only if
#           dqrat-check is found: dqrat-check verifies <trace>.qrat (against
#           a copy of the formula with its free variables bound, if it has any)
#   noqrat  for true formulas: qrp2rup writes no QRAT proof <trace>.qrat (it
#           would refute the negated formula, which no checker is given)
#   aig     for formulas given as a formula file only (qrp2rup then runs with
#           -a), and only if aigtoaig is found: aigtoaig reads the AIGER
#           strategy <trace>.aag; aagcheck.py checks its interface, definitions
#           and dependencies, and cadical finds the AIG conjoined with the
#           matrix (false formula) or the negated matrix (true formula)
#           unsatisfiable: the strategy wins
check_translation() {
	local dir="$1" trace="$2" value="$3" formula="$4"
	local qcir="" qdimacs="$formula"
	if [[ "$formula" == *.qcir ]]; then
		qcir="$formula"
		qdimacs=""
	fi

	local aig_opt=""
	[[ $HAVE_AIG == 1 && -n "$formula" ]] && aig_opt="-a"
	timeout "$TIMEOUT" "$QRP2RUP" -v $aig_opt "$trace" $formula > "$dir/qrp2rup.log" 2>&1
	code=$?
	grep -q '^OK$' "$dir/qrp2rup.log" && ok=1 || ok=0

	problems=()
	first_fail=0
	if [[ $code == 124 ]]; then
		problems+=("exit: qrp2rup timed out after $TIMEOUT s")
		first_fail=$FAIL_TIMEOUT
		return
	elif [[ $code != 0 || $ok != 1 ]]; then
		problems+=("exit: code $code, OK line: $( [[ $ok == 1 ]] && echo yes || echo no)")
		first_fail=$FAIL_EXIT
		return
	fi

	local h
	if ! h="$(check_header "$trace.cnf")"; then
		problems+=("header: $h")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_HEADER
	fi

	# The rup and grat checks read the repaired CNF. If the repair fails (awk
	# out of memory, or the file size limit), they would only report the broken
	# file, so they are skipped and the repair is reported instead.
	local repaired=1
	if ! repair_header "$trace.cnf" "$trace.fixed.cnf" 2> "$dir/repair-header.log"; then
		repaired=0
		problems+=("header: repair_header failed, rup and grat not checked (see repair-header.log)")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_TOOL
	fi

	if [[ $repaired == 1 ]]; then
		timeout "$TIMEOUT" "$DRATTRIM" "$trace.fixed.cnf" "$trace.rup" > "$dir/drat-trim.log" 2>&1
		if [[ $? == 124 ]]; then
			problems+=("rup: drat-trim timed out after $TIMEOUT s")
			[[ $first_fail == 0 ]] && first_fail=$FAIL_TIMEOUT
		# drat-trim ends its verdict lines with a carriage return
		elif ! tr '\r' '\n' < "$dir/drat-trim.log" | grep -q '^s VERIFIED'; then
			problems+=("rup: drat-trim did not verify (see drat-trim.log)")
			[[ $first_fail == 0 ]] && first_fail=$FAIL_RUP
		fi

		timeout "$TIMEOUT" "$GRATCHK" unsat "$trace.fixed.cnf" "$trace.rup" "$trace.grat" > "$dir/gratchk.log" 2>&1
		if [[ $? == 124 ]]; then
			problems+=("grat: gratchk timed out after $TIMEOUT s")
			[[ $first_fail == 0 ]] && first_fail=$FAIL_TIMEOUT
		elif ! grep -q '^s VERIFIED' "$dir/gratchk.log"; then
			problems+=("grat: gratchk did not verify (see gratchk.log)")
			[[ $first_fail == 0 ]] && first_fail=$FAIL_GRAT
		fi
	fi

	local cert_cnf="$trace.cert" cert_what="strategy CNF"
	if [[ -n "$qcir" ]]; then
		cert_cnf="$dir/cert-tseitin.cnf"
		cert_what="strategy CNF conjoined with the gate definitions of the QCIR file"
		"$PYTHON" "$REGRESSION_DIR/qcir2cnf.py" "$qcir" "$cert_cnf" "$trace.cert" > "$dir/qcir2cnf.log" 2>&1
	fi
	timeout "$TIMEOUT" "$CADICAL" -q "$cert_cnf" > "$dir/cadical-cert.log" 2>&1
	local cert_code=$?
	if [[ $cert_code == 124 ]]; then
		problems+=("cert: cadical timed out after $TIMEOUT s")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_TIMEOUT
	elif [[ $cert_code != 10 ]]; then
		problems+=("cert: $cert_what is not satisfiable (see cadical-cert.log)")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_CERT
	fi

	if [[ $HAVE_DQRAT == 1 && -n "$qdimacs" && "$value" == false ]]; then
		local dqrat_formula="$qdimacs"
		bind_free "$qdimacs" "$dir/dqrat-formula.qdimacs" && dqrat_formula="$dir/dqrat-formula.qdimacs"
		timeout "$TIMEOUT" "$DQRATCHECK" "$dqrat_formula" "$trace.qrat" > "$dir/dqrat-check.log" 2>&1
		if [[ $? == 124 ]]; then
			problems+=("dqrat: dqrat-check timed out after $TIMEOUT s")
			[[ $first_fail == 0 ]] && first_fail=$FAIL_TIMEOUT
		elif ! grep -q '^s VERIFIED' "$dir/dqrat-check.log"; then
			problems+=("dqrat: dqrat-check did not verify (see dqrat-check.log)")
			[[ $first_fail == 0 ]] && first_fail=$FAIL_DQRAT
		fi
	fi

	if [[ "$value" == true && -e "$trace.qrat" ]]; then
		problems+=("noqrat: qrp2rup wrote a QRAT proof for a true formula")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_DQRAT
	fi

	if [[ -n "$aig_opt" ]]; then
		check_aig "$dir" "$trace" "$value" "$formula"
	fi
}

# the aig check of check_translation
check_aig() {
	local dir="$1" trace="$2" value="$3" formula="$4"
	if ! timeout "$TIMEOUT" "$AIGTOAIG" "$trace.aag" "$dir/strategy.aig" > "$dir/aigtoaig.log" 2>&1; then
		problems+=("aig: aigtoaig cannot read the strategy $trace.aag (see aigtoaig.log)")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_AIG
		return
	fi
	if ! timeout "$TIMEOUT" "$PYTHON" "$REGRESSION_DIR/aagcheck.py" "$formula" "$trace.aag" "$value" "$dir/strategy-check.cnf" > "$dir/aagcheck.log" 2>&1; then
		problems+=("aig: $(head -1 "$dir/aagcheck.log") (see aagcheck.log)")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_AIG
		return
	fi
	timeout "$TIMEOUT" "$CADICAL" -q "$dir/strategy-check.cnf" > "$dir/cadical-aig.log" 2>&1
	local aig_code=$?
	if [[ $aig_code == 124 ]]; then
		problems+=("aig: cadical timed out after $TIMEOUT s")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_TIMEOUT
	elif [[ $aig_code != 20 ]]; then
		problems+=("aig: the AIGER strategy does not win: the check CNF is not unsatisfiable (see cadical-aig.log)")
		[[ $first_fail == 0 ]] && first_fail=$FAIL_AIG
	fi
}
