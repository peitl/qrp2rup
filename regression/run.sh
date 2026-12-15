#!/bin/bash
#
# End-to-end regression test for qrp2rup.
#
# For every case in cases.txt, runs qrp2rup on the stored trace and checks its
# outputs; the checks (exit, header, rup, grat, cert, dqrat, noqrat, aig) are described at
# check_translation in lib.sh.
#
# For an xfail case (known bug) or a reject case (invalid trace), qrp2rup is
# expected to fail with a nonzero exit code and no OK line; a reject=PATTERN
# case must also print a message matching PATTERN.
# An xfail case that passes is reported as XPASS and counts as a failure, so
# that cases.txt gets updated.
#
# Usage: regression/run.sh [case-name ...]     (default: all cases)
#
# Tool paths: see lib.sh (QRP2RUP, DRATTRIM, CADICAL, GRATCHK, DQRATCHECK,
# AIGTOAIG, PYTHON, TIMEOUT).
#   KEEP=1      keep the working directory even if all cases pass

HERE="$(cd "$(dirname "$0")" && pwd)"
source "$HERE/lib.sh"

require_tools "$QRP2RUP" "$DRATTRIM" "$CADICAL" "$GRATCHK"
detect_dqrat
detect_aig

WORK="$(mktemp -d)"
echo "qrp2rup:  $QRP2RUP"
echo "work dir: $WORK"
echo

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

	check_translation "$dir" "$trace" "$value" "$formula"

	if [[ "$expect" == reject || "$expect" == reject=* ]]; then
		pattern=""
		[[ "$expect" == reject=* ]] && pattern="${expect#reject=}"
		if [[ $code != 0 && $ok == 0 && -n "$pattern" ]] && ! grep -q -E "$pattern" "$dir/qrp2rup.log"; then
			echo "FAIL   $name  (rejected, but without a message matching $pattern; see qrp2rup.log)"
			((num_fail++))
		elif [[ $code != 0 && $ok == 0 ]]; then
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
