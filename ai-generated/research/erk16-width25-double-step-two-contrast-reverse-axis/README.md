# Original rank-one sixth fit: two-contrast reverse-axis exits

Consider an original strictly explicit width-25
ordinary order-sixteen tableau over a field of
characteristic zero or \(103\). Assume
\((f_6,f_7,f_8)=(7,8,10)\), exactly fifteen physical
seed rows at fifteen distinct labels, and actual
sixth fit rank one. In the cell with exactly two
numerical contrasts, the conclusions below hold:

* The physical origin cannot be a seed, for either
  blind rank \(h=6\) or \(7\).
* At \(h=6\), if the latest physical contrast uses
  a numerical label occurring at exactly one
  contrast row, then the cell is excluded when
  the origin is in contrast or \(Q_\ast(1)=0\).
* At \(h=7\), a survivor has physical origin in
  contrast, and the nonorigin contrast must have
  a true causal tap on a missing blind-clock
  functional with nonzero clock. This is a
  necessary condition, not an exclusion.

The two distinct numerical labels are a hypothesis.
In particular neither the \(h=6\) repeated last label
nor the six-dimensional actual blind kernel with an
extra dead origin is silently discarded.

## 1. Actual input and the divided seed-origin veto

Use the original band \(E_8^\perp=dK[Y]_{\le5}(y)\)
and live zero-seed unit-clock terminal from the
[lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md).
The
[sixth-fit construction](../erk16-width25-f6-seven-two-mark-refund/README.md)
furnishes actual degree bounds \((6,5)\) for a nonzero
pair \((Q_\ast,P_\ast)\), with kernel
\(U=F_6\cap\mathcal H\), here of dimension six.
Set \(V=ybQ_\ast(y)-dP_\ast(y)\).
The one-dimensional seventh step is \(F_7=F_6+CF_6\),
because clock stability would incur the genuine
three-dimensional outgoing Hermite gain. On the
fifteen original distinct seed labels the two scalar
directions \(Q_\ast,YQ_\ast\) are independent. Thus
\(F_7\cap\mathcal H=U\) and \(U\) is clock-invariant.
At \(h=6\), in particular, the whole blind carrier
is contained in \(F_6\).

If the origin is seed, purity gives \(Q_\ast(1)=P_\ast(1)=0\).
Divide by \(Y-1\) to obtain degrees \((5,4)\).
The new contrast vanishes on all seed rows except
possibly the unique seed origin (because the seed
labels are distinct). The two old nonunit contrast
labels remain nonzero and unchanged in their
physical support. Any new support can occur only
at reflected label one: the original seed origin,
and possibly any extra live zero-seed row of that
same clock. With at most two numerical labels the
quintic fit's moment law and anchored Cauchy Gram
give a contradiction, just as in the
[three-contrast packet](../erk16-width25-double-step-three-contrast-single-reverse/README.md).
Hence the new support has exactly three numerical
labels, with one and two other distinct labels
\(a,b\). The true moments weighted by
\((1-Y)(Y-a)(Y-b)\) give the divided fit proportional
to \(D/((Y-a)(Y-b))\), where \(D\) is the monic
degree-seven Jacobi polynomial of that packet.
The possible seed term is the physical origin and
cannot be the latest supported row. The latest
row is a live zero-seed receiver (possibly at
one), so the original unmasked full-\(E_8\) reverse
port for degree \((5,4)\) applies. Its primitive
fails at each of \(a,b,1\), by the exact scalar
check below. Thus the origin cannot be seed.
No divided pure fit at the first seed coordinate
was used or claimed.

## 2. Refund the single sixth-degree reverse read at \(h=6\)

Assume now \(h=6\) and the origin is in contrast or
\(Q_\ast(1)=0\). The actual pure kernel contains
every compensated blind axis. Since it lies in
\(F_6\subset F_7\), terminal visibility gives each
physical blind weight zero, so each literal blind
axis is in \(F_6\). For an actual sixth lift \(w\)
let \(q(X)=Q_\ast(1-X)\). Compensate all the blind
values of \(q(c)-w\) by those true sixth axes; call
the resulting column \(\theta\in E_6\). Then
\(C\theta\in E_7\). Apart from terminal, its support
is exactly the original contrast: it is zero on
seed, compensated blind, and any noncontrast live
zero-seed nonunit row where \(q\) vanishes. If the
physical origin is outside contrast it has \(q(0)=0\)
by the hypothesis of this subcase, so it adds no
support. On the contrasts \(\theta_i=q(c_i)\ne0\).

Define the true defect
\[
                          \rho=A^T V-b\,J(YQ_\ast)(y).
\]
The actual reverse primitive defect for \(YQ_\ast\)
has degree at most seven and belongs to the paid
\(E_7\)-annihilator; the \(A^T(dP_\ast)\) term
transfers one actual advance and then a scalar
multiplier of degree at most five, giving grade
\(7+1+5=13\) against \(d\). Thus
\(\rho\in E_7^\perp\). This is a grade-seven,
not grade-eight, cover. Its terminal value is
zero by strict transpose and \(y_t=0\).

Pairing \(\rho\) with \(\theta,C\theta\) gives two
Vandermonde moments on the two distinct numerical
contrast labels. Each pooled value
\(\sum_{i:c_i=x}\rho_i q(x)\) at a contrast
label is zero. At a label occurring at just one
physical contrast this is an **individual** zero.
Hence at the latest physical contrast with a
singleton label, strictness gives
\(I_{0,a}(YQ_\ast)=0\) with no unidentified
reverse discrepancy.

If the origin is in contrast, the other numerical
label is \(a\ne0,1\), since a singleton latest
label cannot be the physical origin. The seven
weighted Jacobi moments using the numerical hull
give \(Q_\ast\) proportional to \(D/(Y-a)\).
If the origin is outside contrast and
\(Q_\ast(1)=0\), both labels \(a,b\) avoid one,
and the same moments give \(Q_\ast\) proportional
to \((Y-1)D/((Y-a)(Y-b))\). In either case the
one exact reverse primitive at \(a\) is nonzero
by the stand-alone scalar replay.

## 3. What the rank-seven blind carrier still leaves

At \(h=7\) the \(15+7+2+1=25\) count gives two
distinct physical contrasts and makes the origin
either seed or contrast. The seed case is excluded
as above, so the actual origin is a contrast and
the other contrast has nonzero forward clock \(x\).

The invariant sixth kernel \(U\) has codimension one
in \(\mathcal H\); write \(\alpha\) for the scalar of
\(C\) on the quotient. For the raw column
\(\theta_0=q(c)-w\), its blind values have a
compensated representative \(g\in\mathcal H\), and
\((C-\alpha)g\in U\subset E_7\). Therefore pairing
\(\rho\) with \((C-\alpha)\theta_0\in E_7\) removes
this blind term (the terminal value of \(\rho\)
is zero). If \(\alpha=0\), the original origin
contribution drops out and the remaining
nonorigin contrast gives \(x q(x)\rho_i=0\),
again yielding the impossible exact single
reverse primitive for \(D/(Y-a)\). Thus \(\alpha\ne0\).

If the actual nonorigin contrast row had zero
tap on every blind axis, then
\(\rho_g=(A^T V)_g=0\) for each blind \(g\):
the other contrast is the first original stage,
and \(b_g J(YQ_\ast)(y_g)=0\) by blindness.
The same two raw \(\theta_0,C\theta_0\) tests
would then refund the exact reverse read.
Moreover \(A U\subseteq F_7\) vanishes at the
contrast, so its individual blind tap functional
is a scalar multiple of the one missing blind
functional, exactly as in the
[single-step leakage geometry](../erk16-width25-single-step-blind-rank-four-leakage/README.md).
A survivor must have a nonzero multiple, and
each physical blind coordinate with nonzero
missing-functional value is strictly earlier
than the internal contrast. These are necessary
guards only.

## Exact scalar check

The run verifies \(D\)'s seven exact moments and the
paid beta Gram, then checks all ordered distinct
roots and the displayed primitive evaluations in
the degree-four splitting field of characteristic
103 and the fully split prime 1033. The finite free
ordered-root quotient argument at 1033 from the
[three-contrast packet](../erk16-width25-double-step-three-contrast-single-reverse/README.md)
then gives the stated nonvanishing in any
characteristic-zero field. No numerical abscissa
ordering, forward stop, or order-seventeen test
is used. Run with Python and python-flint:

    python3 replay.py
