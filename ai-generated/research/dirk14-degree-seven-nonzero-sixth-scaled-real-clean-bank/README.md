# Both real Jacobi prints paid by a scaled causal old bank

This is an **exact real twelve-stage old-bank inlet**, not a
full Runge–Kutta method of a claimed order. It moves the old
nonzero clean endpoint away from \(c=1\), and uses actual taps
from earlier appended clean rows. Both genuine size-eight prints
are nonzero multiples of the required shifted Jacobi polynomial.
No late quadrature weights or reverse rows are asserted.

## Geometry and exact row selection

Let \(J_6\) be the primitive normalization of
\(P_6^{(1,1)}(2X-1)\), with leading coefficient 429. Take its
real root
\[
          a\in(.204149909283428848,.204149909283428850),
          \qquad \lambda=1-a .
\]
Scale the initial nine clocks and all coefficients of the
[literal half-trapezoid bank](../dirk14-degree-seven-half-trapezoid-old/README.md)
by \(\lambda\). In unscaled units the three appended clocks
are \(u=1/8,\ t,\ v=1/2\), in this physical order. The true
second clock is selected by the original contact below in the
open interval \((1.17332740,1.17332742)\). All twelve physical
clocks are distinct, with separation greater than .019; every
physical clock is strictly below 1.

For a new unscaled clean row at \(z\), first use the
[first-nine-plus-self square solve](../dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap/README.md)
on \(P_5+F_6\). Denote its two literal uncoupled outputs by
\[
     F(z)=\big(A_o c^6-z^7/7,\ A_o(c^3h)\big)_z .
\]
An additional tap from an earlier clean clock \(y\) must be
compensated on the fixed first nine and the same self by its
full lower feature vector. Let \(D_z\) be the scalar degree-five
decoder on those ten basic coordinates. The **true change in
both original reads** per extra unit tap is
\[
      \epsilon(y,z)
       =\big(y^6-D_z(c^6)(y),\ -D_z(c^3h)(y)\big).
\]
The minus sign is the actual zero value of \(c^3h\) at the
earlier clean row. Both components in the replay are computed
from the same original feature inverse, not from a prescribed
late polynomial.

Put \(K(z)=zJ_6(1-\lambda z)\). The first appended clean row at
\(u\) has no extra old-clean donors. Its nonzero \(F(u)\) and
live \(K(u)\) fix the two target columns on the next rows:
\(F(u)K(z)/K(u)\). The second row's original compatibility is
the undivided determinant
\[
 \det\big(\epsilon(u,t),\ F(u)K(t)-F(t)K(u)\big)=0 .
\]
The literal determinant numerator has opposite strict signs at
the given rational ends, with nonzero derivative on the whole
contact interval and a live denominator at the root. These
are certified for the exact isolated \(a\) by outward arithmetic.
The second row's tap is determined by its nonzero marked
component; the determinant gives the other actual read. The
third row has both earlier clean donors, for which
\(\lvert\det(\epsilon(u,v),\epsilon(t,v))\rvert>2\cdot10^{-6}\).
Its two true corrections are a live square solve.
All three extra donor coefficients are individually nonzero.
At every row the exact lower equations are solved after
subtracting the high taps' original \(P_5+F_6\) data.
There is no coefficient into a later physical row.

## Paid old formulas and remaining scope

After scaling, both measured size-eight print columns are
nonzero multiples of \((X-1)J_6(X)\), \(X=1-c\). The two
inherited clean endpoints have zero prints, agreeing with
\(J_6(a)=0\) and the factor \(X-1\). The three new measurements
follow from the true \(F(u)K(z)/K(u)\) equations, with the
shared scaling factor \(\lambda^7\). This polynomial has
zero moments against \(X,\ldots,X^6\) and nonzero constant
moment \(-1/56\). These integrations are exact rational
identities. The actual two prints are proportional on the
five measured copies, as required; their difference after
subtracting that multiple is physically nonzero and independent
of \(F_6,c^3h,c^4h\) on the dirty old donors.

The full old \(P_7+F_6\) decoder is live, including the
\(c^7\) coefficient of \(D(c^3h)\). All measured rows are
pure through size seven: each solves the original \(P_5\)
primitive and the four zero \(F_6\) actions, so actual earlier
rooted profiles and then its self profiles are pure by induction
on size. The two initially inherited clean endpoints are
unchanged up to scale and are pure through eight. The independent
outward census evaluates all 200 original old rooted profiles,
with all claimed measured comparisons checked. This verifies
the old physical inlet, not any weighted order conditions for
a twenty-stage completion. The actual late weighted chronology
and global scalar moments still have to be paid.

## Exact replay

The exact unscaled first-clean solver is pinned. The source
checks the real Jacobi and contact boxes, original two-direction
tap and degree-seven decoder pivots, and the genuinely assembled
old rows and both actual prints.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
