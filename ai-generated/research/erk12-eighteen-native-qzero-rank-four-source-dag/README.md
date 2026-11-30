# Source-only native real rank-four Q=0 replay

The exact dependency delta has 10 immutable source modules relative to published baseline `0b368f8324e4081fef9e1fcaed22cc555cf5fea8`. No generated OLean files are included. Build in the supplied topological order under the reviewed exact Lean and Mathlib pins and add the private output directory ahead of baseline project OLeans. The published source dependencies are listed with exact hashes. The baseline may be a verified descendant if every used predecessor source is unchanged.

Recreate the JSON with:

    python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH 0b368f8324e4081fef9e1fcaed22cc555cf5fea8

From the source root, preserving a single direct Lean thread:

    export LEAN_PATH="$FRESH:$BASELINE_OLEANS:$MATHLIB_OLEANS"
    jq -r '.orderedSources[] | [.module, .source] | @tsv' replay-dag.json |
      while IFS="$(printf '	')" read -r module path; do
        lean -j1 -M2200 -o "$FRESH/$module.olean" "$WORKER_RESEARCH/$path" || exit $?
      done

This replay checks the actual module theorem and its standard axioms; it is not a full width-18 exclusion.
