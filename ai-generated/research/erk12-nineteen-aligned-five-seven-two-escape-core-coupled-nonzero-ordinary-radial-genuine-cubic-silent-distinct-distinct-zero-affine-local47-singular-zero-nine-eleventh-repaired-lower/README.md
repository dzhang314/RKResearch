# Actual eleventh clock spectrum in the repaired \((0,9)\) frame

**Proposition.** In the paid real nineteen-stage regular zero-affine \((0,9)\) chart, retain the genuine whole-middle identity, exact lower coprimality, and the original physical guards of the [repaired lower source](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-eleventh-scaled-donor-source/README.md). The actual eleventh clock is integral at the chosen place above \(47\). Its residue is \(15\), \(36\), or \(2\). At \(15\) the actual eleventh head and the three compensated tap variables are integral, with \(\bar V_{11}=0\) and \(\bar W_{11}=-4/3\). At \(36\) the actual eleventh head has a pole. The third case is a double root only in residue, and this proposition gives no normalization there. None of these three physical branches is excluded here. The unrestricted real ERK12 interval remains **19–20**.

## 1. Evaluate only the repaired original equations

Write \(y,z,Y\) for the actual near old late, far old late, and tenth clocks, and \(\delta=X-2\) for the receiver variable. The [source, §§1–2](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-eleventh-scaled-donor-source/README.md) replaces the original donor variables by
\[
  \left(m_y+m_Y,\ \tau_z/\delta,\ t m_Y\right),
  \qquad m_j=\frac{(j-2)V_j\tau_j}{\delta}.
\]
The first donor column reduces to \(b_0=(-1/2,3/2,-3/2,15)^\top\). The third is the actual column difference \((b_Y-b_y)/t\), not the unrepaired near/tenth determinant. In the source formula for that column use \(\overline{(y-2)/t}=35,\ \bar V_y=44,\ \bar V_Y=43,\ \overline{Q(2)/t}=36\). These are the physical values from the [second square](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-second-square/README.md). They give \((14,29,26,42)^\top\) for the repaired column.

Use the actual far clock and its two old heads for the second column. In each of the other three rows the recovered combined interpolation is of degree at most three. Its residue is specified by the literal and filled values at \(1,2\), the derivative at \(2\) from the true harmonic remainder, and the true untapped far value at \(29\). The [first-five normalization and coefficient cancellation](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-ingress/README.md) allow these calculations without reducing a pole. The replay does the first-five confluence and all four receiver/donor rows; in lexicographic row-triple order the actual donor minors reduce to \((46,12,23,19)\). Hence, in particular, the original three compensated donor columns are independent in residue.

Write \(\mathsf I,\mathsf H\) for the denominator and head numerator of this **eleventh** system (not the earlier pair defining the chart). The exact source gives caps \(2,5\) and the residue factors \(\overline{\mathsf I}=\delta I_1,\ \overline{\mathsf H}=\delta^2 H_3\). The computed polynomials over \(\mathbb F_{47}\) are
\[
 I_1=5X+8,\qquad
 H_3=11X^3+26X^2+46X+45=(X-2)^2(11X+23).
\]
The \(4\times4\) determinant convention is the same in both: the head column is first, replaced by the negative constant column for the numerator. The factors above are residue factorizations, not divisions of the true polynomials by additional exact factors.

## 2. The true quartic and the three physical alternatives

The [source, §3](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-eleventh-scaled-donor-source/README.md#3-exact-caps-and-which-residue-cases-remain) clears the actual \(t^2\)-scaled square by \(\mathsf I^2\). The true cap before deflation is ten, and all factors in the monic product
\[
          (X-1)Q\mathcal T(X-X_{10})
\]
are paid by the actual earlier padded rows with each unready tap set to zero. The six roots are distinct in characteristic zero under the stated guards. Several reduce to \(2\); that residue collision neither adds an exact factor nor allows an old label to be discarded. Thus the **true** quotient \(\mathcal U\) has integral coefficients and degree at most four. At the actual new eleventh clock \(\mathcal U(X_{11})=0\). The full reduction computed from the old scaled square is
\[
 \bar{\mathcal U}=25 I_1H_3
  =12X^4+45X^3+46X^2+20X+23 .
\]
Its \(X^4\) coefficient \(12\) is a unit. If \(v(X_{11})<0\), the \(X^4\) term would be the unique term of smallest valuation, a contradiction. This proves integrality over every extending place; even if the residue field is larger than \(\mathbb F_{47}\), these are all geometric roots since the displayed polynomial splits there.

* At \(15=-23/11\) the reduction of \(\mathsf I\) is a unit and that of \(\mathsf H\) is zero. The exact Cramer system gives \(\bar V=0\) and \(\bar W=-4/3\) by the physical marker. All three compensated variables are integral because the determinant is a unit and the columns and constants are integral. This gives no bounded-unweighted-tap claim: recovering \(\tau_Y\) can cost \(t^{-3}\), recovering \(\tau_y\) can cost \(t^{-2}\), and the recovery of \(\tau_z\) here uses only the unit receiver \(\delta\).
* At \(36=-8/5\), \(\overline{\mathsf I}(36)=0\) and \(\overline{\mathsf H}(36)\ne0\). In the actual identity \(\mathsf I(X_{11})V_{11}=\mathsf H(X_{11})\), the right hand side is a unit, so its denominator is nonzero and \(v(V_{11})<0\). This is a pole to analyze, not an inconsistent rank test.
* At \(2\), both head polynomials vanish in residue and \(\bar{\mathcal U}\) has multiplicity two. Neither the clock separation nor the individual head and tap scales follow from the reduced factorization. No exclusion is asserted in that case.

Written algebraic proof with an exact residue replay, not native Lean. One diagnostic run took under one second.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 20s python -B replay.py | diff -u replay.expected.txt -
