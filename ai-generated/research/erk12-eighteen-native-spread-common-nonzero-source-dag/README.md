# Source replay of the original visible nonzero-numerator exclusion

The JSON is the exact topological source-only delta for the
original sharp visible numerator theorem and its rank-one
contradiction. It checks the selected baseline project-import
hashes and each new source's immutable manifest. The optional
coprime-only endpoint is independent and is not redundantly
included unless imported by the final theorem.

Regenerate with the indicated commit from the JSON:

```sh
python make_replay_dag.py CLEAN_CHECKOUT WORKER_RESEARCH JSON_BASELINE
```

For an independent direct replay, make a fresh output directory,
put it first on LEAN_PATH before the pinned Mathlib and published-baseline
project roots, then compile each listed source in recorded order
as `lean -j1 -M2200 -o FRESH/MODULE.olean SOURCE`. No worker-built
experimental module need be imported; only immutable published
dependencies and these new sources are used. The final printed
axiom set is standard only; no compiler finite receipt.
