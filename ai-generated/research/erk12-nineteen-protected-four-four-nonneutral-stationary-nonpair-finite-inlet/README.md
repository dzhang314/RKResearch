# An original non-pair invariant row permits at most 226 normalized real first-seven prefixes

**Theorem.** In the real stationary nonneutral protected four/four ERK12 chart at width nineteen, an original invariant relation that is not a pair must be a three-coordinate relation at the **later** positive fixed failure, at clock \(a\) and zero amplitude. In its [order-preserving pair normal form](../erk12-nineteen-protected-four-four-nonneutral-stationary-pair-normal-form/README.md), the two nondirty unscored \(a\)-raws have amplitudes **zero and \(P(a)\)**, not merely two distinct unknown numbers. After the free nonzero \(\theta=c_2\), all of the first seven rows of this representative belong to a list of **226 necessary algebraic real shapes**. They are not asserted to extend to order twelve. The result also applies to any already-paired original tableau satisfying this binary \(a\)-raw condition.

## 1. Where an original non-pair can live

By the pair-normal theorem, any non-pair has its entire invariant relation supported on three nondirty sites \(I,J,18\) with \(I<J<18\), with the same clock, same amplitude and three distinct accessory phases. In this notation the support is \(I,J,18\). Its first two accessory phases are nonzero. In the transformed tableau stage \(I\) retains its nonzero accessory, the phases at \(J,18\) are zero, and the transformed ordinary triple weights are \(0,0,m\) with \(m\ne0\). After omitting 18 *only for equal feature evaluations*, the adjusted score at \(J\) is exactly \(m\). The score at \(I\) is zero, and it is a nondirty unscored site.

Use the [retained bank](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md). If \(J\) were canonical, its clock would not be \(a\), and its earlier unscored same-clock \(I\) would be the unique spare \(k\). But the bank proves the strict amplitude mismatch \(w_k\ne P(c_k)\), impossible at the same amplitude as a canonical \(J\). Thus \(J\) is a scored zero-amplitude fixed failure, neither physical 1 nor the terminal. If it were the earlier positive fixed failure, then in the original its nonzero accessory phase would make it nonindividual, contradicting the [earlier-honesty theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-earlier-honest/README.md). Therefore it is the **later** positive fixed failure, at \(a\), and its original stage is nonindividual.

On the original three zero-amplitude sites the actual square \(w^2-P(a)w\) vanishes. The nondirty \(a\)-fibre of \(U\) is spanned by the restriction of one accessory, which is nonzero there. The square belongs to that dimension-one restriction, so it vanishes on the *whole* nondirty fibre. Hence every nondirty amplitude at \(a\) is zero or \(P(a)\). The pair-normal transformation preserves the clock and amplitude vectors exactly. Its two nondirty unscored \(a\)-raws have distinct amplitudes by the bank, proving the binary property. From here onward work with that pair representative; the explicit 226 count concerns its rows, not literal entries at an original transformed coordinate.

## 2. All first-seven clocks, amplitudes and branch choices

Write \(p\) for the monic scalar normalization of the cubic \(P\); divide the amplitude \(w\) by the same nonzero scale in the following comparisons. Let \(t=c_3\ne0\), \(V_i=w_i/w_3\) and \(x_i=c_i/t\). The genuine [first-six](../erk12-nineteen-nonneutral-four-three-first-six/README.md) and [seventh-row](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md) equations give \(x_4=x_5=2, V_4=-4,V_5\ne-4\), \(x_6,x_7\notin\{0,1,2\}\), and \(V_6=x_6^2(2-x_6)\ne0\). If \(x_7\ne x_6\), the same nonzero harmonic formula holds at 7. In the unequal-amplitude repeat case the two raw amplitudes at \(a\) will specify \(V_7\) below. The [four-canonical exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-canonical-prefix-exclusion/README.md) already requires an \(a\)-raw among 3,6,7 whenever \(2t\ne a\). The spare is always in 3–7 by the earlier-honesty theorem.

**A. \(2t=a\).** The two raws are 4,5. Since \(V_4=-4\ne0\), the binary condition forces \(w_3=-p(a)/4\) and \(V_5=0\). The spare must be physical 3: otherwise 3 would be canonical and \(p(a)+4p(a/2)=0\), which fails in all twenty root orders (also checked in the [previous root tests](../erk12-nineteen-protected-four-four-nonneutral-stationary-virtual-earlier-prefix/README.md)). Then 6 and 7 are distinct canonical sites, with normalized clocks equal to any ordered pair of distinct real roots of
\[
 H(v)=p(tv)/[-p(a)/4]-v^2(2-v).
\]
These are genuine cubics, squarefree and avoiding \(0,1,2\). Root counting gives at most 60 shapes in this case.

**B. \(2t\ne a,\ t=a\).** Stage 3 is the nonzero \(a\)-raw and \(w_3=p(a)\). One of 4,5 is canonical and the other is the spare. It cannot be canonical 4, because \(p(2a)+4p(a)\ne0\); thus 5 is canonical with \(V_5=p(2a)/p(a)\). Neither 6 nor 7 is at \(a=t\); they are distinct canonical sites. Their normalized clocks are the two roots in either order of
\[
    [p(tv)/p(t)-v^2(2-v)]/(v-1).
\]
The quadratic is squarefree and avoids \(0,1,2\). The real count is at most 34 shapes.

**C. \(2t\ne a,\ t\ne a\).** Stage 3 is canonical, since the spare is in 4,5. At least one of physical 6,7 is an \(a\)-raw; the first such row is harmonic with nonzero amplitude, including when 6,7 repeat. Therefore its amplitude equals \(p(a)\). This gives
\[
          p(a)t^3-p(t)a^2(2t-a)=0.
\]
Remove the factor \(t-a\) already handled in B. The remaining cubic is squarefree, shares no roots with \(t(t-a)(2t-a)p(t)p(2t)(p(2t)+4p(t))\), and has nonzero leading term for the physical harmonic equation. Thus once again 4 is the spare and \(V_5=p(2t)/p(t)\). In the physical clock variable, the three harmonic roots are now \(t,a,z\), with
\[
                   z=-p(0)t^2/[a(t^3+p(t))].
\]
The checker verifies that \(z\) is distinct from \(0,t,a,2t\) on the full residual cubic, without discarding exceptional denominator roots. There are precisely three allowed symbolic continuations per real \(t\): the ordered sixth/seventh clocks may be \((a,z),(z,a)\), both harmonic, or \((a,a)\) with \(V_6=p(a)/p(t)\) and \(V_7=0\) by the binary condition. These three types across all ordered roots give at most 132 shapes.

These data specify actual physical coefficients up to \(\theta\), not just the abscissae. Given \(t,\theta,x_6,x_7,V_5,V_6,V_7\), the cited first-six formulas fix all taps through physical 6. Equation (1) and the two compensated moment equations in the cited seventh-row result fix the \(7\to6\) coefficient, the third coefficient and the sum of the 4/5 coefficients in row 7. The genuine \(A_0V=(1-x)V\) separates its two 4/5 coefficients since \(V_5\ne V_4\); the second coefficient comes from \(w=A d\), the first from the row sum. No root sorting constraint is imposed on physical order. The sum \(60+34+132=226\) uses exact Sturm sign variation at both infinities over the fixed degree-eight Lobatto field. Arb only certifies signs at the chosen real embedding; univariate arithmetic and all coprimality checks are exact.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
