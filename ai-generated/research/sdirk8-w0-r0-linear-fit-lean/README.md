# Lean verification of the W = 0 first residual

The theorem `actual_quadratic_W0_r0_fit_checked` checks the original first residual modulo X^33, with no coefficient-tape hypothesis. It is stated over any characteristic-zero field with elements satisfying the two stated square-root equations. The four lengths and twelve prefix zeros are checked separately; all 120 remaining signed scalar comparisons are proved with kernel decision procedures in strips of at most eight (including the prior singleton). No packed evaluation of the large common scale is needed.

All sixteen strips and their join were built twice on stock Lean 4.36.0; each pair of compiled outputs was byte-identical. The canonical import audit uses only `propext`, `Classical.choice` and `Quot.sound`. The independent exact-arithmetic receipt is pinned separately. This verifies only the first residual on the quadratic W = 0 branch, not either later residual or the ten-stage exclusion.

From the repository root, check source pins with `sha256sum -c ai-generated/research/sdirk8-w0-r0-linear-fit-lean/LEAN_INPUTS.sha256`. After building the listed modules from `ai-generated/lean`, use `lake env lean -j1 ../research/sdirk8-w0-r0-linear-fit-lean/Audit.lean` from that Lean package.
