# Source-only cold replay graph for the full guarded rank-three Q=0 exit

Baseline: 666ca1e6c21ffde977d4ae934f0f07ba57f2b3ac. Reproduce with
python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH 666ca1e6c21ffde977d4ae934f0f07ba57f2b3ac
and compare ordered-sources.json. The names follow exact direct
imports, with previously published sources pinned by hash. There
are no compiler-leaf or external root-evaluation dependencies.
Use a clean private native output path in pinned Lean 4.36.0 on
the exact Mathlib build. For each new listed module use
lean -j1 -M2200 -o FRESH/Module.olean Module.lean, in order.
This proves the complete stated real sharp all-raw Q=0 rank-three
chart, not other head lengths or a general native width-18 bound.
