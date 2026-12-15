#!/bin/bash
#
# Tests of the helper functions in lib.sh that run.sh does not cover.
#
# Usage: regression/lib-test.sh      (exit 0 if all tests pass)

HERE="$(cd "$(dirname "$0")" && pwd)"
source "$HERE/lib.sh"

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
num_fail=0

check() {
	local name="$1" ok="$2"
	if [[ $ok == 1 ]]; then
		echo "PASS   $name"
	else
		echo "FAIL   $name"
		((num_fail++))
	fi
}

# repair_header: comments, blank lines and every problem line are dropped,
# one correct problem line comes first
printf 'c a comment\np cnf 9 9\n1 -2 0\n\np cnf 1 1\n-3 0\nc another\n2 0\n' > "$WORK/small.cnf"
printf 'p cnf 3 3\n1 -2 0\n-3 0\n2 0\n' > "$WORK/small.expected"
repair_header "$WORK/small.cnf" "$WORK/small.out"
cmp -s "$WORK/small.out" "$WORK/small.expected" && ok=1 || ok=0
check "repair_header: header, comments, blank lines" $ok

printf '' > "$WORK/empty.cnf"
repair_header "$WORK/empty.cnf" "$WORK/empty.out"
[[ "$(cat "$WORK/empty.out")" == "p cnf 0 0" ]] && ok=1 || ok=0
check "repair_header: empty file" $ok

# repair_header streams: a CNF of 18 MB is repaired with 100 MB of virtual
# memory (the version that kept all clauses in memory failed at ~580k lines
# and left an empty file; the sweep's 1-6 GB CNFs failed the same way under
# 8 GB)
awk 'BEGIN {
	srand(1)
	print "p cnf 1 1"
	for (i = 0; i < 1000000; i++)
		print int(rand() * 5000) + 1, -(int(rand() * 5000) + 1), int(rand() * 5000) + 1, 0
}' > "$WORK/big.cnf"
( ulimit -v 100000; repair_header "$WORK/big.cnf" "$WORK/big.out" ) 2> "$WORK/big.err"
code=$?
[[ $code == 0 && "$(head -n 1 "$WORK/big.out" | cut -d' ' -f4)" == 1000000 && $(wc -l < "$WORK/big.out") == 1000001 ]] && ok=1 || ok=0
check "repair_header: 1M clauses in 100 MB" $ok
[[ $ok == 1 ]] || cat "$WORK/big.err"

# check_translation reports a failed repair_header as such (FAIL_TOOL) and
# skips the rup and grat checks, instead of letting drat-trim and gratchk fail
# on the broken file. The failure is forced by a file size limit below the
# size of f1's repaired CNF (the way a big CNF fails under ulimit -f).
mkdir "$WORK/f1"
cp "$HERE/cases/f1.qdimacs" "$HERE/cases/f1.qdimacs.qrp" "$WORK/f1/"
(
	# the real repair_header, run under a file size limit of 0
	eval "$(declare -f repair_header | sed '1s/repair_header/repair_header_real/')"
	repair_header() { ( ulimit -f 0; repair_header_real "$@" ); }
	check_translation "$WORK/f1" "$WORK/f1/f1.qdimacs.qrp" false "$WORK/f1/f1.qdimacs" > /dev/null 2>&1
	printf '%s\n' "$first_fail" "${problems[@]}" > "$WORK/f1/result"
)
{ read -r ff; mapfile -t probs; } < "$WORK/f1/result"
[[ $ff == $FAIL_TOOL && "${probs[0]}" == "header: repair_header failed"* && ! -e "$WORK/f1/drat-trim.log" && ! -e "$WORK/f1/gratchk.log" ]] && ok=1 || ok=0
check "check_translation: failed repair_header reported, rup and grat skipped" $ok
[[ $ok == 1 ]] || { echo "  first_fail=$ff"; printf '  %s\n' "${probs[@]}"; }

echo
[[ $num_fail == 0 ]] && echo "all passed" || echo "$num_fail failed"
[[ $num_fail == 0 ]]
