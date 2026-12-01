# Source-only cold replay graph for the two-early-mark exit

Baseline: 088620fc8537035ba0cb53f0576af70f961a16f9. Reproduce with
python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH 088620fc8537035ba0cb53f0576af70f961a16f9
and compare ordered-sources.json. The names follow exact direct
imports, with previously published sources pinned by hash. There
are no compiler-leaf or external root-evaluation dependencies.
Use a clean private native output path in pinned Lean 4.36.0 on
the exact Mathlib build. For each new listed module use
lean -j1 -M2200 -o FRESH/Module.olean Module.lean, in order.
The physical endpoint assumes the second mark is before the
fourth opening, not the entire two-mark case.
