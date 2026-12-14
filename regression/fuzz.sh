#!/bin/bash
#
# Fuzz qrp2rup end to end: generate random QDIMACS formulas with qbfuzz.py
# (or QCIR formulas with Qute's qcir-fuzz.jar) and check each with
# check-one.sh (solver trace -> qrp2rup -> checks).
# Replaces the old test_correctness* scripts in the repository root.
#
# Usage: regression/fuzz.sh [N]
#   runs N formulas (default: until the first failure)
#
# On a failure, the formula and all outputs are saved in
# regression/fuzz-failures/<solver>-<seed>/, and the formula is minimized
# (qbfdd.py for QDIMACS, qcirdd.py for QCIR) into min.qdimacs / min.qcir
# there, keeping the kind of failure (the exit code of check-one.sh).
#
# Environment (besides SOLVER etc. of check-one.sh and the tool paths of lib.sh):
#   SEED         seed of the first formula (default: random); formula i uses
#                SEED+i, so "SEED=<seed> regression/fuzz.sh 1" redoes one formula
#                (QDIMACS only: qcir-fuzz.jar takes no seed, the seed is only a name)
#   QCIR=1       generate QCIR formulas with qcir-fuzz.jar (needs SOLVER=qute);
#                they have two blocks (forall, exists) and are almost always true
#   QCIR=2       generate QDIMACS with qbfuzz.py and convert it to QCIR with
#                qdimacs2qcir.py (both truth values, many blocks; needs SOLVER=qute)
#   FREE=1       give the QDIMACS formulas free variables: free.py drops about a
#                third of the prefix variables from the prefix (QDIMACS only; needs
#                SOLVER=depqbf or depqbf-ld, since Qute refuses free variables)
#   QCIRFUZZ     (default: ../qute-internal/test/qcir-fuzz.jar next to the repository)
#   QCIRFUZZ_OPTS  arguments of qcir-fuzz.jar (default: "4 8", the smallest allowed)
#   QBFUZZ       (default: qbfuzz.py in the repository root)
#   QBFUZZ_OPTS  qbfuzz options (default: alternate between the parameter sets
#                of the old test_correctness and test_correctness_ld scripts)
#   QBFUZZ_TIMEOUT  seconds per qbfuzz run (default: 10); a seed that exceeds
#                it is skipped (qbfuzz.py loops forever on some seeds)
#   QBFDD        (default: qbfdd.py in the repository root)
#   MINIMIZE=0   do not minimize failures
#   DD_TIMEOUT   timeout per qbfdd test run in seconds (default: 60)
#   KEEP_GOING=1 do not stop at the first failure
# A check whose tool runs out of time (TIMEOUT, see lib.sh) is counted, but
# not treated as a failure.

HERE="$(cd "$(dirname "$0")" && pwd)"
source "$HERE/lib.sh"

N="${1:-0}"
SOLVER="${SOLVER:-qute}"
export SOLVER
SEED="${SEED:-$(( (RANDOM << 15) | RANDOM ))}"
QBFUZZ="${QBFUZZ:-$HERE/../qbfuzz.py}"
QBFDD="${QBFDD:-$HERE/../qbfdd.py}"
QCIRFUZZ="${QCIRFUZZ:-$HERE/../../qute-internal/test/qcir-fuzz.jar}"
QCIRFUZZ_OPTS="${QCIRFUZZ_OPTS:-4 8}"
MINIMIZE="${MINIMIZE:-1}"
DD_TIMEOUT="${DD_TIMEOUT:-60}"
FAILURES="$HERE/fuzz-failures"

QBFUZZ_SETS=(
	"-v 85 -c 120 -r 0.5 --min=4 --max=7 -s 15"
	"-v 96 -c 384 -r 0.5 --min=2 --max=64 -s 32"
)

if [[ "$QCIR" == 1 || "$QCIR" == 2 ]]; then
	if [[ "$SOLVER" != qute ]]; then
		echo "ERROR: QCIR input needs SOLVER=qute" >&2
		exit $FAIL_TOOL
	fi
	if [[ "$QCIR" == 1 && ! -r "$QCIRFUZZ" ]]; then
		echo "ERROR: cannot find qcir-fuzz.jar at $QCIRFUZZ (set QCIRFUZZ)" >&2
		exit $FAIL_TOOL
	fi
	ext=qcir
	MINIMIZER="$HERE/qcirdd.py"
fi
if [[ "$FREE" == 1 ]]; then
	if [[ -n "$QCIR" && "$QCIR" != 0 ]]; then
		echo "ERROR: FREE=1 needs QDIMACS (not QCIR)" >&2
		exit $FAIL_TOOL
	fi
	if [[ "$SOLVER" == qute ]]; then
		echo "ERROR: FREE=1 needs SOLVER=depqbf or depqbf-ld (Qute refuses free variables)" >&2
		exit $FAIL_TOOL
	fi
fi
if [[ "$QCIR" != 1 ]]; then
	if [[ ! -r "$QBFUZZ" ]]; then
		echo "ERROR: cannot find qbfuzz.py at $QBFUZZ (set QBFUZZ)" >&2
		exit $FAIL_TOOL
	fi
fi
if [[ -z "$QCIR" || "$QCIR" == 0 ]]; then
	ext=qdimacs
	MINIMIZER="$QBFDD"
	if [[ "$MINIMIZE" != 0 && ! -r "$QBFDD" ]]; then
		echo "NOTE: qbfdd.py not found at $QBFDD, failures will not be minimized"
		MINIMIZE=0
	fi
fi

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

echo "solver: $SOLVER, first seed: $SEED$( [[ "$FREE" == 1 ]] && echo ", free variables")"

num_true=0
num_false=0
num_unknown=0
num_timeout=0
num_fail=0
num_skipped=0
# qbfuzz.py can loop forever on some seeds (it redraws clauses that reduce to
# units); give it QBFUZZ_TIMEOUT seconds and skip the seed otherwise
run_qbfuzz() {
	timeout "${QBFUZZ_TIMEOUT:-10}" python3 -W ignore "$QBFUZZ" $opts --seed=$seed -o "$1" > /dev/null
}
skip_seed() {
	echo "qbfuzz.py timed out for seed $seed: skipped" >&2
	num_skipped=$((num_skipped + 1))
}
i=0
while [[ $N == 0 || $i -lt $N ]]; do
	seed=$((SEED + i))
	i=$((i + 1))
	formula="$WORK/formula.$ext"
	if [[ "$QCIR" == 1 ]]; then
		generator="java -jar $QCIRFUZZ $QCIRFUZZ_OPTS"
		java -jar "$QCIRFUZZ" $QCIRFUZZ_OPTS > "$formula"
	else
		if [[ -n "$QBFUZZ_OPTS" ]]; then
			opts="$QBFUZZ_OPTS"
		else
			opts="${QBFUZZ_SETS[$((seed % ${#QBFUZZ_SETS[@]}))]}"
		fi
		generator="qbfuzz.py $opts --seed=$seed"
		if [[ "$QCIR" == 2 ]]; then
			generator="$generator, converted by qdimacs2qcir.py"
			run_qbfuzz "$WORK/formula.qdimacs" || { skip_seed; continue; }
			python3 "$HERE/qdimacs2qcir.py" "$WORK/formula.qdimacs" "$formula"
		elif [[ "$FREE" == 1 ]]; then
			generator="$generator, free variables by free.py $seed"
			run_qbfuzz "$WORK/bound.qdimacs" || { skip_seed; continue; }
			python3 "$HERE/free.py" "$WORK/bound.qdimacs" "$formula" $seed
		else
			run_qbfuzz "$formula" || { skip_seed; continue; }
		fi
	fi
	rm -rf "$WORK/out"
	result="$("$HERE/check-one.sh" "$formula" "$WORK/out")"
	code=$?

	case "$result" in
		"true OK") num_true=$((num_true + 1)) ;;
		"false OK") num_false=$((num_false + 1)) ;;
		"no answer"*) num_unknown=$((num_unknown + 1)) ;;
		*" TIMEOUT"*) num_timeout=$((num_timeout + 1)) ;;
	esac

	# a timeout of a checking tool says nothing about qrp2rup: count it only
	if [[ $code != 0 && $code != $FAIL_TIMEOUT ]]; then
		num_fail=$((num_fail + 1))
		faildir="$FAILURES/$SOLVER-$seed"
		rm -rf "$faildir"
		mkdir -p "$FAILURES"
		mv "$WORK/out" "$faildir"
		echo "$generator" > "$faildir/generated-by.txt"
		echo
		echo "FAIL (seed $seed, exit code $code): $faildir"
		echo "$result" | sed 's/^/  /'
		if [[ $code == $FAIL_TOOL ]]; then
			exit $FAIL_TOOL
		fi
		if [[ "$MINIMIZE" != 0 ]]; then
			echo "  minimizing with $(basename "$MINIMIZER") ..."
			if [[ "$ext" == qcir ]]; then
				(cd "$faildir" && python3 "$MINIMIZER" formula.qcir min.qcir "$HERE/check-one.sh" \
					> minimize.log 2>&1)
			else
				(cd "$faildir" && python3 -W ignore "$QBFDD" -S -f $code -t "$DD_TIMEOUT" \
					-o min.qdimacs -O dd-tmp.qdimacs formula.qdimacs "$HERE/check-one.sh" \
					> minimize.log 2>&1)
				rm -f "$faildir/dd-tmp.qdimacs"
			fi
			if [[ -r "$faildir/min.$ext" ]]; then
				echo "  minimized: $faildir/min.$ext"
			else
				echo "  minimization failed, see $faildir/minimize.log"
			fi
		fi
		[[ -n "$KEEP_GOING" ]] || break
	fi
	echo -ne "\rformulas: $i (true $num_true, false $num_false, no answer $num_unknown, checks timed out $num_timeout, seeds skipped $num_skipped), failures: $num_fail"
done
echo
[[ $num_fail == 0 ]]
