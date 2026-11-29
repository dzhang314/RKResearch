# The vanishing-adjoint width is impossible for every penultimate clean before ten

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic ERK11 chart with seven distinct active clean clocks,
\(v\) at physical row 11 and \(u\) at any row at most 9, the
zero-normalization width \(t=3/4\) is impossible. This completes
this specific singular stratum also in the previously untreated
\(u=9,s\le7\) no-adjacency schedules. The overall real stage
interval is unchanged at 17–18.

Use the two literal affine conditions \(Z_1(s),Z_3(s)\) from the
[earliest-width and support packet](../erk11-quadratic-before-ten-earliest-closure/README.md).
The proof of their exact grade accounting and actual support is
unchanged at \(t=3/4\): the affine carrier correction is calibrated
using \(g_d(\theta)=y^5/60\), not the ordinary backward
normalization proportional to \(4t-3\). In the adjacent
\((r,s)=(6,7)\) schedule the independent determinant \(B\) is
also available, without assuming a nonzero forward residual.

## Rational chart of the full real width conic

The earlier chart \(E=0\) is already impossible. For \(E\ne0\),
evaluate the actual earliest relation as \(t=N/E\), so that
\(t=3/4\) means exactly
\[
 4N-3E=5(6r^2-16r+12)+24y(2r-3)+18y^2=0.
\]
At \(r=3/4\) the two values of \(y\) are \(3/4\) (earlier
\(E=0\)) and \(5/4\). The latter is tested directly and the two
norms and coefficient cross have exact constant gcd 1.

Else write \(a=r-3/4\ne0\) and \(y=3/4+ka\). The full conic
factors after substitution as
\[
 a\{1-9k+6(k+1)(3k+5)a\}=0.
\]
At \(k=-1,-5/3\) the affine constant is nonzero, so no
nonvertical finite point is missed. Consequently all remaining
real widths are parametrized by
\[
 a=\frac{9k-1}{6(k+1)(3k+5)},\qquad
 r=3/4+a,\quad y=3/4+ka.
\]
The value \(k=1/9\) would be the already excluded base point.
The replay works with original \(Q=2(t-2)(1-X)^2+3y(1-X)-ty^2\)
throughout, not a substituted formula dividing by \(4t-3\).

## Exact candidate list and paid square

In the parameter \(k\), the numerators of \(B\), the two norms
of \(Z_1,Z_3\), and their coefficient cross have respective
degrees 68, 132, 160, and 134. In the adjacent schedules the
first two have gcd \((k^2+14k/9+1)^3\), with no real roots:
\(9(9k^2+14k+9)=(9k+7)^2+32\). Without adjacency the last
three have gcd \((k^2+14k/9+1)^6P_{100}(k)\), with
\(P_{100}\) squarefree and coprime to the excluded chart factors
and the ordinary determinant numerator. Nothing is assumed
about the slopes of \(Z_1,Z_3\).

There are exactly 14 real \(P_{100}\) roots. Directed checks at
768 bits isolate all of them and certify a positive ordinary
quadratic discriminant at each. Try both orders of the two active
clean clocks \(s,u\). Fourteen of the 28 orders fail at least one
actual affine enclosure. Seven more have three negative effective
weights, incompatible with the nine-coordinate form as in the
[adjoint live closure](../erk11-quadratic-s-eight-u-nine-live-closure/README.md).
The remaining seven have strict nonzero signs of the following
paid square, which does not use the unavailable backward
normalization.

Let \(F_9\) be the full effective hull, \(L\) its Lagrange weight
numerator, and \(f=A(C^2U)-\mathcal I(X^2Q)(C)\), of grade five.
In the complement of nominal polynomials through degree five,
weighted barycentric interpolation gives the degree-at-most-two
numerator \(R_f\), with \(f(x)=R_f(x)/L(x)\) at the nine nodes.
Its three actual values are
\(R_f(0)=0,\ R_f(r)=-I_2(r)L(r),\)
\(R_f(s)=(rI_1(s)-I_2(s))L(s)\), for \(I_j=\mathcal I(X^jQ)\).
They determine \(R_f=X(a+b(X-r))\) without dividing by either
forward value. The exact grade \(5+5\) condition is
\[
 \sum_{x\text{ effective}}\frac{R_f(x)^2}{L(x)F_9'(x)}=0.
\]
The code checks all physical and virtual separations and live
weights before using those denominators, and never assumes
\(f\ne0\). Its exact logs show the sign or incompatible negative
count cutting every ordered candidate.

Run `python replay.py` with Python FLINT 0.9.0, assertions on,
and the mixed/live closure folders as siblings. The four stock
Lean versions verify the cleared chart, positive quadratic,
and square summand scalar cores. The real root census and
graded support proof remain separate.
