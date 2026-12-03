# The original rank-five four-contrast double step in characteristic 103

Assume an original strict explicit width-25 ordinary
order-sixteen tableau in characteristic \(103\), with
\(f_6=7,\ f_7=8,\ f_8=10\), fifteen distinct physical seed
labels on fifteen original seed rows, blind rank five,
actual sixth fit rank two, and four numerical contrast
labels of its genuine quintic generator. This impossible
cell is excluded below with both true one-stop refunds
and their two actual spill ratios. The algebra here is
directly over characteristic 103 and its extensions.
No complete characteristic-zero transfer or wider
stage bound is claimed.

## 1. Actual original ports and their measured spills

The [three-contrast proof](../erk16-width25-double-step-three-contrast-single-reverse/README.md)
earns the true quintic/degree-four pair \((Q_\ast,P_\ast)\)
and excludes a seed origin in this four-label cell.
The physical count \(15+5+4+1=25\) makes the origin
an actual contrast and the other three distinct
contrast clocks \(u,a,z\), in strict physical order.
No numerical ordering is involved. All three are
outside \(\{0,1\}\).

The sixth fit kernel is the whole blind carrier:
\(f_6-r_6=5=h\). As it lies in \(F_7\), terminal
visibility makes each blind weight zero. Thus every
individual blind axis is in \(F_6\), and its true
advance in \(F_7\) vanishes at every original
contrast. Choose a sixth lift \(w\) of \(Q_\ast\),
stripped of those blind coordinates. It is supported
on the seed and its literal first clock mark \(Cw\)
lies in \(F_6\): the lifted partner for \((1-Y)Q_\ast\)
is also in \(F_6\), and after stripping blind
coordinates agrees with \(Cw\) on the seed and is
zero elsewhere. Put \(q(X)=Q_\ast(1-X)\), and strip
the blind values from \(q(c)-w\) using the same
actual axes, obtaining \(\theta\). Its possible
support is the four contrasts and terminal; its
contrast values equal \(q(c_i)\ne0\). We have
\(\theta,C\theta\in E_6\) and \(C^2\theta\in E_7\).

For \(\deg R\le1\) the genuine forward primitive
correction for \(A(R(c)\theta)\) is in \(F_7\):
\(\deg Rq\le6\) and \(R(c)w\in F_6\).
At the first nonorigin contrast the mask \(R=X\)
kills the original origin, so \(I_{0,u}(Xq)=0\).
For degree at most two the genuine correction
\(\delta_R=A(R(c)\theta)-J(Rq)(c)\) is in \(F_8\).
Pair it with \(\theta,C\theta,C^2\theta\) at paid
size sixteen. Its pure value at the origin is zero.
Eliminating the terminal by \(1-X\) leaves the two
moments on the three other contrast rows, each
with weight \((1-c_i)b_i q(c_i)=V_i\).
For \(Z_3=(X-u)(X-a)(X-z)\) this gives the single
line \(\delta_{R,i}V_i=\kappa_R/Z_3'(c_i)\)
on these three actual coordinates. The two
degree-two forward masks \(X^2\) at \(u\) and
\(X(X-u)\) at \(a\) have the same leading term;
their corrections differ by an \(F_7\) column,
zero there. With \(L_\xi=I_{0,\xi}(X(X-u)q)\)
and \(I_{0,u}(Xq)=0\), the resulting exact left ratio
is
\[
                    V_a Z_3'(a)L_a=V_u Z_3'(u)L_u .
\]

In reverse the actual degree-\((5,4)\) full-\(E_8\)
port pays \(I_{z,1}((1-X)q)=0\). For a reflected
degree-one multiplier \(R(Y)\), the genuine
defect \(A^T(R(y)V)-bJ(YRQ_\ast)(y)\) is in
\(E_7^\perp\): the first primitive input has
degree at most seven, and the other term
transfers one advance plus a scalar degree
at most five to the original grade-thirteen
\(d\)-test. It vanishes at the terminal. Pair
with the same three actual columns
\(\theta,C\theta,C^2\theta\), this time at all
four contrast labels. The defect times
\(q(c_i)\) is proportional to
\(1/W'(c_i)\), where \(W=X Z_3\).
Use the **same** mask \(R(Y)=Y-(1-z)\) at the
last and second-last contrast. Both strict
reverse reads are zero. With
\(B_\xi=I_{\xi,1}((1-X)(z-X)q)\), their ratio is
\[
            b_a q(a)W'(a)B_a=b_z q(z)W'(z)B_z .
\]
These are weighted scalar equalities, not
separate unearned zero stops.

Put \(F=qZ_3\). The degree-ten multipliers
\(X Z_3X^j,\ 0\le j\le5\), yield the six
original \(X(1-X)\) zero moments of \(F\).
For any nonorigin contrast root \(\xi\), set
\[
      \eta_\xi=I_{0,1}\!\left(X(1-X)
                           \frac{F(X)-F(\xi)}{X-\xi}\right).
\]
Using the original contrast moment law on
\(W(X)/(X-\xi)\), its degree-three cardinal
polynomial before scaling, gives
\[
       \eta_\xi=V_\xi W'(\xi),\qquad
       V_\xi Z_3'(\xi)=\eta_\xi/\xi,\qquad
       b_\xi q(\xi)W'(\xi)=\eta_\xi/(1-\xi).
\]
Thus the left and right ratios are exactly
\[
     u\eta_a L_a-a\eta_u L_u=0,\qquad
     (1-z)\eta_a B_a-(1-a)\eta_z B_z=0.
\]
All multipliers and charges are from the actual
size-sixteen tableau.

## 2. Direct geometric elimination, including degree loss

Over \(\mathbb F_{103}\) the monic Jacobi polynomials
\(J_6,J_7\) for weight \(X(1-X)\), and \(XJ_7\),
span the weighted zero-moment space through degree
eight. The six-dimensional weighted Gram is
invertible, and the three distinct leading degrees
give the basis. The replay verifies this and
\(J_6,J_7\) coprimality. All polynomial calculations
below are necessary conditions over an arbitrary
extension of the prime field.

If \(u,z\) are not both roots of \(J_7\), their two
rows in the basis \(J_6,J_7,XJ_7\) are independent.
Indeed proportionality with both \(J_7\)-values
nonzero would force \(u=z\) by the last coordinate;
with only one zero value it is impossible by
coprimality. Let \(A=J_6,\ B=J_7\). The normalized
cross product is
\[
 F(X)=B(u)B(z)A(X)+(\mu+\nu X)B(X),\quad
 \mu=\frac{uB(u)A(z)-zA(u)B(z)}{z-u},\quad
 \nu=\frac{A(u)B(z)-B(u)A(z)}{z-u}.
\]
These are polynomial divided differences. If
\(\nu\ne0\), this is the genuine projective sextuple
moment polynomial. Divide by \((X-u)(X-z)\) to get
\(G(X)\). Its actual middle root has \(G(a)=0\);
the normalized quotient \(q=(G(X)-G(a))/(X-a)\)
therefore represents the actual same polynomial at
a solution. Take the four resultants in \(a\) of
\(G(a)\) with the two true outer tests and the
two displayed ratios. Strip **only** the factors
\(u,z,u-1,z-1,u-z,\nu\), all nonzero in this branch
when they occur. Project the resulting four
polynomials on both axes using the first against
the other three. The exact modular gcds are
\(J_7(u)^{150}\) and \(J_7(z)^{150}\). This contradicts
the assumed nondegenerate branch.

If \(\nu=0\), still not both \(J_7\)-roots, and \(F\)
has degree seven, then \(A(u),B(u)\ne0\) and \(F\)
is proportional to \(A(u)B(X)-B(u)A(X)\).
Take its first divided difference at \(u\); its
value at \(z\) is \(\nu=0\). The second divided
difference at \(z\) gives the degree-five polynomial
used for the middle elimination. Use the two true
outer tests only, and divide only the already
excluded coordinate guards and \(A(u),B(u)\).
The two corresponding projections against
\(\nu\), eliminating \(u\), have gcd one in \(z\).
This treats the loss of the leading degree-eight
coefficient separately, not by assuming a generic
resultant degree at that specialization.

For the remaining degree-six case \(F\) is proportional
to \(J_6\). All ordered distinct triples of its
geometric roots fail the two true outer tests.
If both \(u,z\) are roots of \(J_7\) instead, then
\(F=J_7(\beta+\gamma X)\). If \(a\) is not a root
of \(J_7\), \(q\) is proportional to
\(J_7/((X-u)(X-z))\). All 42 ordered outer pairs
fail. If \(a\) is a root, \(q\) is
\(J_7/((X-u)(X-a)(X-z))\) times that affine factor,
and the two true outer tests have rank two on its
two coefficients at all 210 triples. The replay
includes their full geometric splitting fields,
of degrees six and four respectively, instead of
just prime-field points. All projections use the
ordinary polynomial resultant only as a necessary
test at a common finite root, so specialized
leading-coefficient losses do not invalidate them.

This closes the \(h=5,\ r_6=2,\ v=4\) cell in
characteristic 103. It is independent of the
unassigned dead-origin three-label cell and
does not transfer the generic projective
degree-eight projection to characteristic zero.

Run with Python and python-flint:

    python3 replay.py
