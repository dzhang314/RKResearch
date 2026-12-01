# Source-only replay: actual real ERK12 sharp all-raw no-common-root exit

The baseline, immutable source hashes, and exact release order are in
`dag.json`. From a clean published baseline, verify the published
boundary file hashes, build them with the pinned public predecessors,
then compile only the delta in `orderedSources` to a fresh output
directory, keeping that directory first on LEAN_PATH. The exact
Lean commit and Mathlib revision are recorded in the manifest.

Regenerate by running
`python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH BASE`.
Use a serial direct invocation
`lean -j1 -M2200 -o FRESH/Module.olean worker-source/Module.lean`.
No worker OLean, generated cache, or executable test oracle is
part of the delta. The endpoint itself prints only the usual three
Lean/Mathlib axioms. Its actual hypotheses and limitation are in
the endpoint README.
