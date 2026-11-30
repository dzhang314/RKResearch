# Exact unmarked weighted clock spreads, through grade ten

Let the original strict `Fin 16` tableau over a characteristic-zero
field have `HasBetaOrder 1 r` with \(r\ge11\).
Write \(Y_i=1-c_i\), \(h=2bA-bY\) for its **weighted first** seed,
and \(H_n=\operatorname{span}_{k<n}(hY^k)\).
The numerical active \(h\)-labels are the distinct actual values
\(Y_i\) with \(h_i\ne0\); zero values and physical repetitions
are allowed.

The first weighted seed kills \(E_g\) at cost \(g+2\), and the
genuine clock map carries \(E_g\) to \(E_{g+1}\).
Therefore \(H_n\le\operatorname{Ann}(E_g)\) when \(g+n+1\le r\).
With at least five active labels, the
[exact weighted equality frame](../erk12-weighted-eleven-native-equality-frame/README.md)
makes this an equality at \(g=5,n=5\). If there are exactly five
labels, this band is invariant; its exact double annihilator gives
clock stability of \(E_5\). The fixed-five contradiction is separate.

With at least six active labels, the paid result is stronger:
\[
 \operatorname{Ann}(E_{5+j})=H_{5-j},\quad
 \dim E_{5+j}=11+j \quad (0\le j\le5),\qquad
 E_{6+j}=E_{5+j}+Y E_{5+j}\quad(0\le j<5).
\]
In particular \(E_{10}\) is the full actual sixteen-dimensional
space. No fitted detector or optional terminal axis enters.
For each \(j<5\), the current dual band is not invariant: a
shorter polynomial matching its next monomial on the active
numeric sites would have too many roots. Its primal grade
therefore gains rank on literal clock advance. The next,
shorter, paid dual band gives the matching upper bound.
The argument proves equality under the **actual** forward
inclusion at every step, including the \(j=4\) step into \(E_{10}\).

Applied to the
[original ERK12 exceptional prefix](../erk12-eighteen-native-unmarked-beta-prefix/README.md),
this uses the already preserved original \(h\)-labels. It enables
the unmarked single-detector chart, but does not yet exclude
the at-least-six branch.

## Replay

Direct public imports: `ERK12BetaElevenReverseFrame`,
`ERK12WidthEighteenReverseBand` and `ERK12BetaWeightedWords`.
Install their outputs, the repository project and Mathlib
OLeans on LEAN_PATH, then run:

    lean -j1 -M2200 -o ERK12BetaOneUnmarkedSpread.olean ERK12BetaOneUnmarkedSpread.lean

Verified without diagnostics in 19.2 seconds on the repository
pin (Lean 4.36.0, compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Only `propext`, `Classical.choice` and `Quot.sound` are used
by the five printed endpoints.
