# Source-only replay plan for the actual real rank-two exit

The JSON lists the exact pinned project baseline, its direct
source-verified boundary, and the remaining frozen Lean source
files in dependency order. It requires Lean 4.36.0 and the listed
project Mathlib commit. It neither depends on unpublished binaries
nor asserts an ordinary theorem outside the real sharp rank-two
zero-numerator chart.

Regenerate the graph with:

```sh
python make_replay_dag.py CLEAN_PROJECT_CHECKOUT WORKER_RESEARCH JSON_BASELINE
```

Each source hash is checked against its frozen source manifest.
In a fresh output directory, compile each listed module in order
with the public baseline + pinned Mathlib on LEAN_PATH and the
fresh output directory first. Use direct `lean -j1 -M2200 -o`
so no unlisted private project outputs are imported. The final
source prints its axiom dependencies.
