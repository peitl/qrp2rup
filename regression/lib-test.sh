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

echo
[[ $num_fail == 0 ]] && echo "all passed" || echo "$num_fail failed"
[[ $num_fail == 0 ]]
