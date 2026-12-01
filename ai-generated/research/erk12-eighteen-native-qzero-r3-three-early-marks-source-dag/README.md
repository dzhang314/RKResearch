# Source-only checked original rank-three early three-mark exclusion

The delta relative to `ee85671fdbed8f532f481b38dfb951596d4f53f1` contains exactly 3 immutable modules in topological order, with no generated OLeans or numerical receipts. Baseline project import hashes and the exact pinned Lean and Mathlib commits are listed in the JSON. Independently regenerate with:

    python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH ee85671fdbed8f532f481b38dfb951596d4f53f1

Replay:

    export LEAN_PATH="$FRESH:$BASELINE_OLEANS:$MATHLIB_OLEANS"
    jq -r '.orderedSources[] | [.module, .source] | @tsv' replay-dag.json |
      while IFS="$(printf '	')" read -r module path; do
        lean -j1 -M2200 -o "$FRESH/$module.olean" "$WORKER_RESEARCH/$path" || exit $?
      done

This is the actual three-early-mark obstruction, not full head length three.
