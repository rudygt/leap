#!/bin/bash
set -o pipefail
R=$HOME/scratch/fixreq.txt
cd elab
for i in 1 2 3 4 5 6 7 8; do
  rm -f $R
  out=$(LEAP_FIXTURE_STOCK_REQUESTS=$R cargo test --release --test checkpoints -- a_build_module_s_declarations_reach_only_its_importers 2>&1)
  if ! echo "$out" | grep -q "no stock export"; then echo "$out" | tail -40; break; fi
  (cd .. && python3 bench/file-build/fixture-stock.py $R /home/agent/code/leap-scratch/fixture-stock 2>&1 | grep fixture-stock)
done
