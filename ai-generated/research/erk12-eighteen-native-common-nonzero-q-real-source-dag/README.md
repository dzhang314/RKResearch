# Source-only replay of the complete original real nonzero-Q chart

Use dag.json for the immutable public baseline, existing dependency
hashes, exact Lean/Mathlib versions, and topological delta. The
endpoint excludes all nonzero delayed numerators in the explicit
sharp all-raw original tableau chart; its corollary forces Q=0.

Regenerate with
`python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH BASE`.
Build the listed delta with the pinned Lean 4.36 and Mathlib
fc4f59e5 environment in serial direct `lean -j1 -M2200` invocations.
Use a fresh output directory first on LEAN_PATH, then only the
verified published boundary builds and Mathlib. No generated worker
OLean, compiler arithmetic receipt, or external numerical solver
is required. Each final theorem uses only standard Lean axioms.

The detailed scope and proof ledger are in the final endpoint README.
