#!/usr/bin/env bash
# Re-run the valuation prover for every certified case, compare with certificates/, and run the
# independent checks. Run from the repository root:  bash scripts/independent/run_all_checks.sh [python]
set -u
PY="${1:-python}"
OUT="${TMPDIR:-/tmp}/bala_checks"; mkdir -p "$OUT" certificates/independent
fail=0
for spec in "6" "7" "8" "9" "10" "11" "5 --even" "7 --even" "9 --even" "11 --even"; do
  set -- $spec; m=$1; ev=${2:-}
  name="a357559_valprover_m${m}${ev:+_even}.log"
  "$PY" scripts/a357559_valuation_prover.py $m $ev --cert --check > "$OUT/$name" 2>&1
  if diff -q --strip-trailing-cr "$OUT/$name" "certificates/$name" > /dev/null; then echo "prover m=$m $ev: identical to certificates/$name"
  else echo "prover m=$m $ev: DIFFERS from certificates/$name"; fail=1; fi
done
"$PY" scripts/independent/check_cert.py 6 7 8 9 10 11 || fail=1
"$PY" scripts/independent/chain_indep.py 6 7 8 9 10 11 || fail=1
for spec in "6" "7" "8" "9" "10" "11" "7 --even" "9 --even" "11 --even"; do
  set -- $spec; m=$1; ev=${2:-}
  "$PY" scripts/independent/verify_cert.py "certificates/a357559_valprover_m${m}${ev:+_even}.log" $m $ev || fail=1
done
echo "ALL_CHECKS_DONE fail=$fail"
