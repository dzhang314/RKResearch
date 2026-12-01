# Source-only replay plan for the real sharp all-raw exit

The JSON lists the exact published project baseline, its
source-verified direct boundary, and the remaining frozen Lean
source files in dependency order. The first seven new files
form the complete rank-two zero-numerator proof. The eighth
wraps every head length and numerator into the sharp all-raw
theorem on the original `Fin 18` tableau.

Regenerate the graph with:

```sh
python make_replay_dag.py CLEAN_PROJECT_CHECKOUT WORKER_RESEARCH JSON_BASELINE
```

Each source hash is checked against its frozen source manifest.
In a fresh output directory, compile the listed modules in order
with the public baseline + pinned Mathlib on LEAN_PATH and fresh
outputs first. Use direct `lean -j1 -M2200 -o`, one module at a
time; neither a private project binary cache nor a build of
unrelated modules is needed. The two final sources print their
standard axiom dependencies. There is no compiler-arithmetic
leaf in this replay.
