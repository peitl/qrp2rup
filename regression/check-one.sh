#!/bin/bash
#
# Checks qrp2rup end to end on one formula: solve it with a tracing solver,
# translate the trace with qrp2rup, and apply the checks of check_translation
# (lib.sh).
#
# Usage: regression/check-one.sh FORMULA [OUTDIR]
#
# FORMULA is QDIMACS, or QCIR if it ends in .qcir (Qute only; qrp2rup then
# runs without the formula file). If OUTDIR is given, the trace, all qrp2rup
# outputs and the logs are written there and kept; otherwise a temporary
# directory is used and removed.
#
# Exit code: 0 if all checks succeed, or if the solver gives no answer within
# the time limit (nothing to check); otherwise the FAIL_* code of the first
# failed check (see lib.sh). Usable as the test command of qbfdd.py.
#
# Environment (besides the tool paths in lib.sh):
#   SOLVER      qute (default), depqbf, or depqbf-ld (long-distance)
#   QUTE        (default: qute)       QUTE_OPTS    extra options for Qute
#   DEPQBF      (default: depqbf)
#   SOLVER_TIMEOUT  (default: 10, seconds)

HERE="$(cd "$(dirname "$0")" && pwd)"
source "$HERE/lib.sh"

SOLVER="${SOLVER:-qute}"
QUTE="${QUTE:-qute}"
DEPQBF="${DEPQBF:-depqbf}"
SOLVER_TIMEOUT="${SOLVER_TIMEOUT:-10}"

# DepQBF options as in the old depqbf-cert and depqbf-cert-ld scripts
DEPQBF_OPTS="--dep-man=simple --no-qbce-dynamic --no-dynamic-nenofex --no-trivial-truth --no-trivial-falsity --trace"
DEPQBF_QRES_OPTS="--no-lazy-qpup"
DEPQBF_LD_OPTS="--long-dist-res --traditional-qcdcl"

if [[ $# -lt 1 || $# -gt 2 ]]; then
	echo "usage: $0 FORMULA [OUTDIR]" >&2
	exit $FAIL_TOOL
fi
formula_in="$1"
if [[ ! -r "$formula_in" ]]; then
	echo "ERROR: cannot read $formula_in" >&2
	exit $FAIL_TOOL
fi

case "$SOLVER" in
	qute) require_tools "$QUTE" ;;
	depqbf|depqbf-ld) require_tools "$DEPQBF" ;;
	*) echo "ERROR: unknown SOLVER $SOLVER" >&2; exit $FAIL_TOOL ;;
esac
require_tools "$QRP2RUP" "$DRATTRIM" "$CADICAL" "$GRATCHK"
detect_dqrat > /dev/null
detect_aig > /dev/null

if [[ -n "$2" ]]; then
	dir="$2"
	mkdir -p "$dir"
	cleanup=0
else
	dir="$(mktemp -d)"
	cleanup=1
fi

name="$(basename "$formula_in")"
formula="$dir/$name"
[[ "$formula_in" -ef "$formula" ]] || cp "$formula_in" "$formula"
trace="$formula.qrp"

case "$SOLVER" in
	qute)
		timeout "$SOLVER_TIMEOUT" "$QUTE" $QUTE_OPTS --trace "$trace" "$formula" > "$dir/solver.log" 2>&1 ;;
	depqbf)
		timeout "$SOLVER_TIMEOUT" "$DEPQBF" $DEPQBF_OPTS $DEPQBF_QRES_OPTS "$formula" > "$trace" 2> "$dir/solver.log" ;;
	depqbf-ld)
		timeout "$SOLVER_TIMEOUT" "$DEPQBF" $DEPQBF_OPTS $DEPQBF_LD_OPTS "$formula" > "$trace" 2> "$dir/solver.log" ;;
esac
solver_code=$?

case $solver_code in
	10) value=true ;;
	20) value=false ;;
	*)
		echo "no answer from $SOLVER (exit code $solver_code), nothing to check"
		[[ $cleanup == 1 ]] && rm -rf "$dir"
		exit 0 ;;
esac

formula_arg="$formula"
[[ "$name" == *.qcir ]] && formula_arg=""

check_translation "$dir" "$trace" "$value" $formula_arg

if [[ $first_fail == 0 ]]; then
	echo "$value OK"
elif [[ $first_fail == $FAIL_TIMEOUT ]]; then
	echo "$value TIMEOUT"
	for p in "${problems[@]}"; do echo "  $p"; done
else
	echo "$value FAIL"
	for p in "${problems[@]}"; do echo "  $p"; done
fi
[[ $cleanup == 1 ]] && rm -rf "$dir"
exit $first_fail
