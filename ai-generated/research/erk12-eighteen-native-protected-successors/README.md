# The literal two protected successors, or a paid width-sixteen prefix

For a strict `Fin 18` tableau over a characteristic-zero field with
the original ordinary `HasOrder 12`, write \(\beta=bA\), \(Y_i=1-c_i\)
and \(h=2(bY)A-bY^2\). All entries and clocks below refer to
**original physical stages** (one-based in prose). There is no reverse
ordinary order or positivity assumption.

`actual_beta_prefix_of_penultimate_zero` is unconditional: if
\(\beta_{17}=0\), the literal first sixteen rows with the restricted
\(\beta\) have `WeightedNative.HasBetaOrder 1 11`. Ordinary rooted
size twelve pays the genuine transpose tap by `betaOrder_of_tap`.
Strictness makes \(\beta_{18}=0\), so
`prefix_hasBeta_of_suffix_zero` discards exactly the two zero suffix
coefficients. This does not assume clean stage scores or reuse an
ordinary order-eleven theorem for this weighted row.

On the genuine sharp branch \(f_6=7\), the unconditional dichotomy
`actual_sharp_protected_or_beta_prefix` gives either that literal
weighted prefix or `SharpProtectedSuccessors`. In the other branch
\(\beta_{17}=A_{18,17}b_{18}\ne0\), so the terminal is the literal
last active coordinate. The sharp terminal theorem earns \(c_{18}=1\),
the literal axis \(e_{18}\in E_6\), and \(bA=bY\). The read
\(b_{17}Y_{17}\ne0\) earns the living penultimate and \(c_{17}\ne1\).
For the reflected seed, the single possible strict transpose
summand at physical 17 is killed by \(Y_{18}=0\); hence
\(h_{17}=-b_{17}Y_{17}^2\ne0\) and \(h_{18}=0\).
The final feeding coefficient \(A_{18,17}\) is genuine and nonzero.

The theorem `actual_sharp_protected_successors` selects the protected
branch using exactly the explicit provider `NoBetaElevenWidthSixteen K`:

    ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
      (∀ i j, i ≤ j → T i j = 0) →
      WeightedNative.HasBetaOrder 1 11 T w → False

This provider is a theorem argument, not a Lean axiom. The
[written weighted order-eleven threshold](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md)
proves it mathematically but is not yet fully native. In public Lean,
`WeightedNative.weighted_nine_at_least_twelve` gives the short
weighted floor (shifts through 2, effective size at least 9);
`ERK11BudgetFive.no_order_eleven_fin16` is the stricter
**ordinary** theorem, and cannot be substituted here.
The conclusion does not assert quotient stability or the whole
width-eighteen obstruction.

## Replay

Source release order before this module is the width-eighteen
counts/ranks, pure ghost ingress, terminal model, lagged
annihilator and sharp reverse band. The other direct public import is
`RKCert.ReviewedNative.ERKWeightedNativeMoments`. The independent
[raw \(H_6\) kernel](../erk12-eighteen-native-raw-h-kernel/README.md)
is not a build prerequisite; together they supply the original
columns and rows for the
[three-pool suffix argument](../erk12-eighteen-f6seven-universal-nospill/README.md#1-the-strengthened-three-pool-bound).

With those public and research OLean roots on LEAN_PATH, run:

    lean -j1 -M2200 -o ERK12WidthEighteenProtectedSuccessors.olean ERK12WidthEighteenProtectedSuccessors.lean

Verified with the repository-pinned Lean 4.36.0 (compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, in 13.6 seconds.
All five printed endpoints have only `propext`, `Classical.choice`
and `Quot.sound`; no native compiler leaves are used. This is a
pinned Mathlib module, not an Init-only portable certificate.
