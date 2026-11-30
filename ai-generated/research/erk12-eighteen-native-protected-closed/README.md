# Unconditional native protected successors in the sharp ERK12 chart

On the literal original strict `Fin 18` tableau with
ordinary `HasOrder 12` and actual \(f_6=7\), this proves
`actual_sharp_protected_successors_native` over any
characteristic-zero field. It makes no assumption of reverse
order, sign of a weight, or an external weighted-floor theorem.

With \(\beta=bA\), an original zero \(\beta_{17}\) would
give the literal first sixteen rows shift-one rooted order
eleven. The [original exceptional prefix](../erk12-eighteen-native-unmarked-beta-prefix/README.md)
has a nonzero weighted first seed with all the original
sharp \(h\)-labels preserved, at least five.
The [scoped weighted exclusion](../erk12-weighted-eleven-native-at-least-five-exit/README.md)
contradicts precisely that actual prefix. Hence
\(\beta_{17}\ne0\). The previously checked
[protected physical wiring](../erk12-eighteen-native-protected-successors/README.md)
then earns both literal final rows with nonzero weights,
\(c_{18}=1\), \(c_{17}\ne1\), the actual connecting entry
\(A_{18,17}\ne0\), \(e_{18}\in E_6\),
\(bA=bY\), \(h_{17}=-b_{17}Y_{17}^2\ne0\) and \(h_{18}=0\).

This resolves the external provider for the **sharp** width-eighteen
suffix argument; it is **not** a native width-eighteen exclusion
and does not equate the full weighted eleven-stage floor with
the narrower prefix proof. Actual suffix-pool and subsequent
causal quotient work remain separate.

## Replay

Direct public imports: `ERK12BetaOneWideExit` and
`ERK12WidthEighteenUnmarkedBetaPrefix`.
The machine-readable `REPLAY-DAG.json` enumerates the complete
reachable research sources and their direct public dependencies,
in topological order (relative to the usual audited public
project and Mathlib OLean roots). With an independent output
directory in LEAN_PATH ahead of those roots, for each source
in that order use:

    lean -j1 -M2200 -o "$OUT/$MODULE.olean" "$SOURCE"

Verified without diagnostics in 12.6 seconds on the repository
pin Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Both printed actual theorems use only `propext`,
`Classical.choice` and `Quot.sound`. No compiler leaves or
private artifacts are needed.
