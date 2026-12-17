#!/bin/bash
# Run every tests/test_*.sage (and with --examples also the fast Examples/).
# Usage:   tests/run_all.sh [--examples] [test_name ...]
#          SEED=3 tests/run_all.sh        # other random surfaces
#          TIMEOUT=60 tests/run_all.sh    # seconds per test (default 300)
cd "$(dirname "$0")/.."
export PYTHONPATH=.

examples=0
if [ "$1" == "--examples" ]; then examples=1; shift; fi

if [ $# -gt 0 ]; then files=$(for t in "$@"; do echo tests/$t.sage; done)
else files=$(ls tests/test_*.sage); fi
if [ $examples == 1 ]; then
  # skipped: n-pairings is slow (random point search in [n]E(Fp))
  files="$files $(ls Examples/*.sage | grep -v n-pairings)"
fi

failed=0
for f in $files; do
  start=$(date +%s)
  if out=$(timeout ${TIMEOUT:-300} sage -c "load('$f')" 2>&1); then
    echo "PASS  $f  ($(( $(date +%s) - start ))s)"
  else
    echo "FAIL  $f"
    echo "$out" | tail -15 | sed 's/^/      /'
    failed=$((failed + 1))
  fi
done

if [ $failed == 0 ]; then echo "all passed"; else echo "$failed FAILED"; exit 1; fi
