# Cold native source replay of the complete real sharp-rank exclusion

The root of this topologically ordered source-only delta is
`ERK12WidthEighteenSharpReal`, which proves the real original
(f_6=7) contradiction and exact surviving rank pair at width 18.
Actual stage exclusion at (f_6=6) is not included.

Regenerate with the published source commit recorded in JSON:

```sh
python make_replay_dag.py CLEAN_CHECKOUT WORKER_RESEARCH JSON_BASELINE
```

Each delta source hash is checked against its frozen package
manifest. The existing direct project dependency hashes are
read from the selected Git baseline, not from worker native
artifacts. In a fresh output directory compile the listed
modules in order, with that directory first on LEAN_PATH and
then the pinned Mathlib and clean published-baseline project
roots. Use direct `lean -j1 -M2200 -o FRESH/MODULE.olean SOURCE`
for each file. This is a source plan, not a native binary
distribution. The final printed proofs need only standard axioms.
