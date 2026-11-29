# The first grade-five clean read is nonzero when the penultimate clean is before ten

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic ERK11 chart with seven distinct active clean clocks,
\(v\) at physical row 11 and \(u\) at any row at most 9, the first
nonorigin clean clock \(r\) satisfies
\(I_2(r)\ne0\) for \(I_j(X)=\int_0^X Z^j Q(Z)\,dZ\).
No adjacency of the first two early clean rows is assumed.
This eliminates the full boundary of the simple forward adjacent
identity; it does not close a generic ordering or change 17–18.

The [earliest](../erk11-quadratic-before-ten-earliest-closure/README.md)
and [zero-adjoint](../erk11-quadratic-before-ten-zero-adjoint-closure/README.md)
strata are already excluded, so \(E\ne0\) and \(4t-3\ne0\) are live.
The same earlier support packet supplies literal affine
chronology equations \(Z_1(s),Z_3(s)\) on all these schedules.
Their proof accounts for actual clean supports and paid grades,
independently of the value or slope of either equation.

## Whole exact hyperbola

At the first nonorigin clean, \(I_1(r)=0\) by the actual
chronology of the grade-four \(A(CU)\). On the present
hypothetical boundary \(I_2(r)=0\) as well, so if
\(Q=q_2X^2+q_1X+q_0\), with \(q_2,r\ne0\), then
\[
 q_1=-6q_2r/5,\qquad q_0=3q_2r^2/10 .
\]
With the cleared original profile (scaling by live \(E/y\))
the exact read is
\[
 I_2(r)=r^4(9r^2+24ry-36r+15y^2-40y+30)/30 .
\]
The conic factor is \((3r+4y-6)^2-(y-4)^2+10\).
Thus its zero set has the invertible parameter
\(k=15(r+y)-10\ne0\), giving
\[
 r=(k+150/k-20)/6,\qquad y=4-k/10-25/k .
\]
Indeed, writing \(B=3r+4y-6\), the two factors
\(y-4-B=-k/5\) and \(y-4+B=-50/k\) have product 10.
Every finite real width on this conic is covered. Use
\(t=N/E\) without an extra division by any linear function of \(r\).

The two chronology norms and their affine coefficient cross,
with the original unscaled \(Q\) in this one-parameter chart,
have numerator degrees 168, 204, 172 and exact common gcd degree
144. Its irreducible degrees and multiplicities are
\((2,10),(22,2),(24,1),(28,1),(28,1)\).
The quadratic is \(k^2-40k+250\) and divides the actual
ordinary pivot numerator \(D\); it is forbidden, not discarded
on an assumed sign. The others are coprime to \(D\) and the
listed true chart boundaries, including the zero-adjoint width.

## Exact unordered guards and every ordered real fiber

The exact scalar clean pair has hull
\(\phi(X)=X^2-(S/D)X+T/D\).
- The degree-24 factor divides \(T\), so at each of its ten
  real roots one clean label is 0. Either chronology repeats
  the actual clean origin and is excluded.
- One degree-28 factor divides the numerator of
  \(D\phi(r)\), with live denominator; its eight real roots
  similarly repeat the earliest nonorigin clean label.
- The other degree-28 factor divides the numerator of
  \(D\phi(3r/4)\), with live denominator. These six real
  widths have one exactly known clean label \(3r/4\), not
  just a box near it. At each the complementary ordered
  choice \(s=S/D-3r/4\) fails a strict actual affine test.
  In the remaining choice \(s=3r/4\) the concrete forward
  residual is zero in the effective quotient: at the first
  three distinct clean sites \(0,r,s\), its values are zero,
  since \(f(s)=rI_1(s)-I_2(s)=-q_2s^2(s-r)^2(4s-3r)/20\).
  Its weighted barycentric numerator has degree at most two,
  so those three exact separated zeros give \(f=0\).
  The [prior complete concrete-forward-zero case](../erk11-quadratic-vanishing-forward-endpoint/README.md)
  excludes this exact chronological order. No new assumption
  that \(f\) is always nonzero is made in constructing the width list.
- The degree-22 factor makes **both coefficients of both**
  affine equations zero. At its eight real widths the
  ordinary discriminant is strictly positive. Both orders
  are retained at every width; ten orders have three
  negative effective weights and six have a strict sign of
  the paid \(f,p_0,g\) determinant. The tests use the
  [same nine-coordinate construction](../erk11-quadratic-s-eight-u-nine-live-closure/README.md)
  with actual distinct and active guards checked before any
  rational evaluation needing them.

Thus every possible real width on this exact hyperbola is
excluded, including the completely zero affine-remainder family.
Run `python replay.py` with Python FLINT 0.9.0, SymPy 1.14.0
and assertions active. The two linked model folders are needed
as siblings. Stock Lean verifies the cleared conic, moment and
forward factor identities; it does not certify the rooted flag
ranks or directed isolation code.
