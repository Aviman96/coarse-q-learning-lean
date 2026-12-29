#!/usr/bin/env bash
# Reproduce the publication checks without changing the library or dependency pins.
set -euo pipefail

usage() {
  cat <<'HELP'
Usage: scripts/verify.sh [--static | --full] [--cold] [--jobs N] [--output DIRECTORY]

  Default      Check the inputs, index and arithmetic, build both roots, check the
               installed revisions, repeat the build and compile Tests/Core.lean.
  --static     Run the input, index and arithmetic checks only. No Lean required.
  --full       Also check declaration reports, run all 1,780 clients and reproduce
               the documented private-equation visibility failures.
  --cold       Require an absent local .lake/build directory. Never removes files.
  --jobs N     Run up to N independent client processes at once (default 1).
  --output     Save transcripts in a new directory relative to the invoking shell.
HELP
}
fail() { printf '%s\n' "$*" >&2; exit 2; }
mode=default
cold=0
jobs=1
report=
while (( $# )); do
  case "$1" in
    --static|--full)
      [[ $mode == default ]] || fail 'Select at most one verification mode.'
      mode=${1#--} ;;
    --cold) cold=1 ;;
    --jobs)
      shift
      [[ ${1:-} =~ ^[1-9][0-9]*$ ]] || fail 'Expected a positive job count.'
      jobs=$1 ;;
    --output)
      shift
      [[ -n ${1:-} && -z $report ]] || fail 'Expected one new output directory.'
      report=$1 ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; fail "Unknown option $1" ;;
  esac
  shift
done
[[ $mode == full || $jobs == 1 ]] || fail 'Use --jobs with --full.'
[[ $mode != static || $cold == 0 ]] || fail 'Use --cold with a build.'
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
if (( cold )); then
  [[ ! -e $root/.lake/build && ! -L $root/.lake/build ]] || fail 'Use a fresh checkout for --cold.'
fi
if [[ -n $report ]]; then
  mkdir -- "$report"
  report=$(cd -- "$report" && pwd -P)
fi
cd -- "$root"
unset LEAN_PATH LEAN_SRC_PATH
python3 -IB -c 'import sys; sys.exit(0 if sys.version_info >= (3, 10) else "Python 3.10+ required")'
export PYTHONDONTWRITEBYTECODE=1
run_step() {
  local name=$1
  shift
  printf '\n[%s]\n' "$name"
  if [[ -n $report ]]; then
    "$@" 2>&1 | tee "$report/$name.log"
  else
    "$@"
  fi
}

run_step inputs python3 -IB scripts/check_inputs.py
run_step citations python3 -IB scripts/check_axioms.py --check-inputs
run_step clients-inputs python3 -IB scripts/check_clients.py --check-inputs
run_step visibility-inputs python3 -IB scripts/diagnose_visibility.py --check-inputs
run_step catalogue python3 -IB scripts/catalogue.py --check
run_step controls python3 -IB scripts/test_checks.py
run_step arithmetic python3 -IB scripts/check_grids.py

if [[ $mode != static ]]; then
  if [[ -d .lake/packages/mathlib/.git ]]; then
    run_step before python3 -IB scripts/check_inputs.py --dependencies
  fi
  run_step build lake --wfail -KwarningAsError=true build
  run_step dependencies python3 -IB scripts/check_inputs.py --dependencies
  run_step recheck lake --wfail -KwarningAsError=true build
  run_step core lake env lean -DwarningAsError=true Tests/Core.lean
fi
if [[ $mode == full ]]; then
  if [[ -n $report ]]; then
    run_step axioms python3 -IB -u scripts/check_axioms.py --output "$report/declarations"
    run_step axioms-readback python3 -IB scripts/check_axioms.py --check-logs "$report/declarations"
    run_step visibility python3 -IB -u scripts/diagnose_visibility.py --output "$report/visibility"
    run_step visibility-readback python3 -IB scripts/diagnose_visibility.py --check-logs "$report/visibility"
    run_step clients python3 -IB -u scripts/check_clients.py --jobs "$jobs" --output "$report/clients"
    run_step clients-readback python3 -IB scripts/check_clients.py --check-logs "$report/clients"
  else
    run_step axioms python3 -IB -u scripts/check_axioms.py
    run_step visibility python3 -IB -u scripts/diagnose_visibility.py
    run_step clients python3 -IB -u scripts/check_clients.py --jobs "$jobs"
  fi
fi
if [[ $mode != static ]]; then
  run_step after python3 -IB scripts/check_inputs.py --dependencies
fi
result="Passed $mode verification."
if [[ $mode == full ]]; then
  result="$result Reproduced the 39 documented private-equation failures and their controls."
fi
if [[ -n $report ]]; then
  printf '%s\n' "$result" > "$report/PASS"
fi
printf '\n%s\n' "$result"
