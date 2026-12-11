#!/bin/bash
set -o pipefail
cd elab
cargo test --release -- a_heap_declaration_goes_out_as_zero 2>&1 | grep "test result\|a_heap"
cargo test --release --test checkpoints -- a_build_module_s_declarations_reach_only_its_importers zygote_leaves_constants_no_process_computed a_lane_build_s_prepared_code_reaches_the_store lanes_build_each_module_once 2>&1 | tail -60
