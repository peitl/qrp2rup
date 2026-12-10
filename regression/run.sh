#!/bin/bash
#
# End-to-end regression test for qrp2rup.
#
# For every case in cases.txt, runs qrp2rup on the stored trace and checks:
#   exit    qrp2rup exits 0 and prints OK
#   header  the combined CNF <trace>.cnf has exactly one problem line, on line 1,
#           and its clause count matches the number of clauses in the file
#   rup     drat-trim verifies <trace>.rup against the combined CNF (with its
#           header repaired, so that this check is independent of the previous), i.e. the
#           combined CNF (formula + strategy) is unsatisfiable: the strategy wins
#   cert    the strategy CNF <trace>.cert on its own is satisfiable (sanity check
#           against a vacuous, inconsistent strategy)
#   dqrat   for false QDIMACS cases only, and only if dqrat-check is found:
#           dqrat-check verifies <trace>.qrat against the formula
#
# For an xfail case (known bug) or a reject case (invalid trace), qrp2rup is
# expected to fail with a nonzero exit code and no OK line.
# An xfail case that passes is reported as XPASS and counts as a failure, so
# that cases.txt gets updated.
#
# Usage: regression/run.sh [case-name ...]     (default: all cases)
#
# Tool paths can be overridden from the environment:
#   QRP2RUP     (default: the qrp2rup binary in the repository root)
#   DRATTRIM    (default: drat-trim)
#   CADICAL     (default: cadical)
#   DQRATCHECK  (default: dqrat-check; the dqrat check is skipped if not found)
#   TIMEOUT     (default: 60, seconds per tool call)
#   KEEP=1      keep the working directory even if all cases pass

HERE="$(cd "$(dirname "$0")" && pwd)"
QRP2RUP="${QRP2RUP:-$HERE/../qrp2rup}"
DRATTRIM="${DRATTRIM:-drat-trim}"
CADICAL="${CADICAL:-cadical}"
DQRATCHECK="${DQRATCHECK:-dqrat-check}"
TIMEOUT="${TIMEOUT:-60}"

for tool in "$QRP2RUP" "$DRATTRIM" "$CADICAL"; do
	if ! command -v "$tool" > /dev/null; then
		echo "ERROR: cannot find $tool" >&2
		exit 2
	fi
done
HAVE_DQRAT=1
if ! command -v "$DQRATCHECK" > /dev/null; then
	HAVE_DQRAT=0
	echo "NOTE: $DQRATCHECK not found, skipping the dqrat check"
fi

WORK="$(mktemp -d)"
echo "qrp2rup:  $QRP2RUP"
echo "work dir: $WORK"
echo

# repair_header CNF OUT: writes CNF with all problem lines replaced by one
# correct problem line, so that the rup check does not depend on the header check
repair_header() {
	awk '
		/^c/ || /^p/ { next }
		NF > 0 {
			nclauses++
			lines[nclauses] = $0
			for (i = 1; i <= NF; i++) { v = ($i < 0 ? -$i : $i); if (v > maxvar) maxvar = v }
		}
		END {
			print "p cnf " maxvar + 0 " " nclauses + 0
			for (i = 1; i <= nclauses; i++) print lines[i]
		}' "$1" > "$2"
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

num_fail=0
num_pass=0
num_xfail=0

while read -r name value expect rest; do
	[[ -z "$name" || "$name" == \#* ]] && continue
	if [[ $# -gt 0 ]]; then
		wanted=0
		for arg in "$@"; do [[ "$arg" == "$name" ]] && wanted=1; done
		[[ $wanted == 1 ]] || continue
	fi

	dir="$WORK/$name"
	mkdir -p "$dir"
	cp "$HERE/cases/$name" "$HERE/cases/$name.qrp" "$dir/"
	formula="$dir/$name"
	trace="$dir/$name.qrp"

	# QCIR traces are translated without the formula file, as Stefan does
	formula_arg="$formula"
	[[ "$name" == *.qcir ]] && formula_arg=""

	timeout "$TIMEOUT" "$QRP2RUP" -v "$trace" $formula_arg > "$dir/qrp2rup.log" 2>&1
	code=$?
	grep -q '^OK$' "$dir/qrp2rup.log" && ok=1 || ok=0

	problems=()
	if [[ $code != 0 || $ok != 1 ]]; then
		problems+=("exit: code $code, OK line: $( [[ $ok == 1 ]] && echo yes || echo no)")
	else
		h="$(check_header "$trace.cnf")" || problems+=("header: $h")

		repair_header "$trace.cnf" "$trace.fixed.cnf"
		timeout "$TIMEOUT" "$DRATTRIM" "$trace.fixed.cnf" "$trace.rup" > "$dir/drat-trim.log" 2>&1
		tr '\r' '\n' < "$dir/drat-trim.log" | grep -q '^s VERIFIED' || problems+=("rup: drat-trim did not verify (see drat-trim.log)")

		timeout "$TIMEOUT" "$CADICAL" -q "$trace.cert" > "$dir/cadical-cert.log" 2>&1
		[[ $? == 10 ]] || problems+=("cert: strategy CNF is not satisfiable (see cadical-cert.log)")

		if [[ $HAVE_DQRAT == 1 && "$name" == *.qdimacs && "$value" == false ]]; then
			timeout "$TIMEOUT" "$DQRATCHECK" "$formula" "$trace.qrat" > "$dir/dqrat-check.log" 2>&1
			grep -q '^s VERIFIED' "$dir/dqrat-check.log" || problems+=("dqrat: dqrat-check did not verify (see dqrat-check.log)")
		fi
	fi

	if [[ "$expect" == reject ]]; then
		if [[ $code != 0 && $ok == 0 ]]; then
			echo "PASS   $name  (rejected)"
			((num_pass++))
		else
			echo "FAIL   $name  (invalid trace not rejected: exit code $code, OK line: $( [[ $ok == 1 ]] && echo yes || echo no))"
			((num_fail++))
		fi
	elif [[ "$expect" == xfail ]]; then
		if [[ ${#problems[@]} == 0 ]]; then
			echo "XPASS  $name  (passes now: update cases.txt)"
			((num_fail++))
		elif [[ $code != 0 && $ok == 0 ]]; then
			echo "XFAIL  $name"
			((num_xfail++))
		else
			echo "FAIL   $name  (known failure, but qrp2rup does not report it: exit code $code, OK line: $( [[ $ok == 1 ]] && echo yes || echo no))"
			((num_fail++))
		fi
	else
		if [[ ${#problems[@]} == 0 ]]; then
			echo "PASS   $name"
			((num_pass++))
		else
			echo "FAIL   $name"
			for p in "${problems[@]}"; do echo "         $p"; done
			((num_fail++))
		fi
	fi
done < "$HERE/cases.txt"

echo
echo "$num_pass passed, $num_xfail known failures, $num_fail failed"
if [[ $num_fail == 0 && -z "$KEEP" ]]; then
	rm -rf "$WORK"
else
	echo "outputs kept in $WORK"
fi
[[ $num_fail == 0 ]]
