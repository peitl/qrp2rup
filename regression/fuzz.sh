#!/bin/bash
#
# Fuzz qrp2rup end to end: generate random QDIMACS formulas with qbfuzz.py
# and check each with check-one.sh (solver trace -> qrp2rup -> checks).
# Replaces the old test_correctness* scripts in the repository root.
#
# Usage: regression/fuzz.sh [N]
#   runs N formulas (default: until the first failure)
#
# On a failure, the formula and all outputs are saved in
# regression/fuzz-failures/<solver>-<seed>/, and the formula is minimized
# with qbfdd.py into min.qdimacs there, keeping the kind of failure (the exit
# code of check-one.sh).
#
# Environment (besides SOLVER etc. of check-one.sh and the tool paths of lib.sh):
#   SEED         seed of the first formula (default: random); formula i uses
#                SEED+i, so "SEED=<seed> regression/fuzz.sh 1" redoes one formula
#   QBFUZZ       (default: qbfuzz.py in the repository root)
#   QBFUZZ_OPTS  qbfuzz options (default: alternate between the parameter sets
#                of the old test_correctness and test_correctness_ld scripts)
#   QBFDD        (default: qbfdd.py in the repository root)
#   MINIMIZE=0   do not minimize failures
#   DD_TIMEOUT   timeout per qbfdd test run in seconds (default: 60)
#   KEEP_GOING=1 do not stop at the first failure

HERE="$(cd "$(dirname "$0")" && pwd)"
source "$HERE/lib.sh"

N="${1:-0}"
SOLVER="${SOLVER:-qute}"
export SOLVER
SEED="${SEED:-$(( (RANDOM << 15) | RANDOM ))}"
QBFUZZ="${QBFUZZ:-$HERE/../qbfuzz.py}"
QBFDD="${QBFDD:-$HERE/../qbfdd.py}"
MINIMIZE="${MINIMIZE:-1}"
DD_TIMEOUT="${DD_TIMEOUT:-60}"
FAILURES="$HERE/fuzz-failures"

QBFUZZ_SETS=(
	"-v 85 -c 120 -r 0.5 --min=4 --max=7 -s 15"
	"-v 96 -c 384 -r 0.5 --min=2 --max=64 -s 32"
)

if [[ ! -r "$QBFUZZ" ]]; then
	echo "ERROR: cannot find qbfuzz.py at $QBFUZZ (set QBFUZZ)" >&2
	exit $FAIL_TOOL
fi
if [[ "$MINIMIZE" != 0 && ! -r "$QBFDD" ]]; then
	echo "NOTE: qbfdd.py not found at $QBFDD, failures will not be minimized"
	MINIMIZE=0
fi

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

echo "solver: $SOLVER, first seed: $SEED"

num_true=0
num_false=0
num_unknown=0
num_fail=0
i=0
while [[ $N == 0 || $i -lt $N ]]; do
	seed=$((SEED + i))
	i=$((i + 1))
	if [[ -n "$QBFUZZ_OPTS" ]]; then
		opts="$QBFUZZ_OPTS"
	else
		opts="${QBFUZZ_SETS[$((seed % ${#QBFUZZ_SETS[@]}))]}"
	fi

	formula="$WORK/formula.qdimacs"
	python3 -W ignore "$QBFUZZ" $opts --seed=$seed -o "$formula" > /dev/null
	rm -rf "$WORK/out"
	result="$("$HERE/check-one.sh" "$formula" "$WORK/out")"
	code=$?

	case "$result" in
		"true OK") num_true=$((num_true + 1)) ;;
		"false OK") num_false=$((num_false + 1)) ;;
		"no answer"*) num_unknown=$((num_unknown + 1)) ;;
	esac

	if [[ $code != 0 ]]; then
		num_fail=$((num_fail + 1))
		faildir="$FAILURES/$SOLVER-$seed"
		rm -rf "$faildir"
		mkdir -p "$FAILURES"
		mv "$WORK/out" "$faildir"
		echo "qbfuzz.py $opts --seed=$seed" > "$faildir/generated-by.txt"
		echo
		echo "FAIL (seed $seed, exit code $code): $faildir"
		echo "$result" | sed 's/^/  /'
		if [[ $code == $FAIL_TOOL ]]; then
			exit $FAIL_TOOL
		fi
		if [[ "$MINIMIZE" != 0 ]]; then
			echo "  minimizing with qbfdd.py ..."
			(cd "$faildir" && python3 -W ignore "$QBFDD" -S -f $code -t "$DD_TIMEOUT" \
				-o min.qdimacs -O dd-tmp.qdimacs formula.qdimacs "$HERE/check-one.sh" \
				> qbfdd.log 2>&1)
			rm -f "$faildir/dd-tmp.qdimacs"
			if [[ -r "$faildir/min.qdimacs" ]]; then
				echo "  minimized: $faildir/min.qdimacs ($(grep -vc '^[cpae]' "$faildir/min.qdimacs") clauses)"
			else
				echo "  minimization failed, see $faildir/qbfdd.log"
			fi
		fi
		[[ -n "$KEEP_GOING" ]] || break
	fi
	echo -ne "\rformulas: $i (true $num_true, false $num_false, no answer $num_unknown), failures: $num_fail"
done
echo
[[ $num_fail == 0 ]]
