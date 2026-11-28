# A rational boundary germ for the free inner product

Fix an actually split outer geometry of the regular
[moving origin-root chart](../erk10-fifteen-moving-outer/README.md)
over \(\mathbb Q\). Write \(T(Y)=(Y-f)(Y-g)(Y-h)\),
\(B(Y)=Y(Y-1)(Y-c)\), \(V=V_c\) for the terminal cubic,
and \(\beta=V(0)/T(0)\).
Assume the usual nonzero \(c,T(0)\) and write
\[
  P_\tau(Y)=Y(Y-c)+\tau(1+\omega Y).
\]
Its roots are the inner pair. The two exact symmetric head equations
determine a quadratic \(Y^2-s(\tau)Y+p(\tau)\) through their
rational determinant. The [last reciprocal equality](../erk10-fifteen-origin-reciprocal/README.md)
does not add an equation in \(\tau\) on the regular chart.

Define
\[
  E_0=I(BT\,Y(Y-c)),\quad E_1=I(YBT\,Y(Y-c)),\quad
  \ell_j=I\bigl(Y^j(Y-1)(Y-c)P_0(V-\beta T)\bigr).
\]
One actual outer moment gives \(E_1=R E_0\): if
\(F_j=I(BT(Y-R)Y^j)\) then
\(E_1-R E_0=F_2-cF_1=0\).
At the boundary \(\tau=0\) the first symmetric head equation
therefore reads
\[
  c^2 E_0(Rs-p-R^2)=0.
\]
If \(E_0\ne0\), it forces a head root at the terminal
ordinate \(R\). The second head row has determinant
\(-c^2 E_0(\ell_1-R\ell_0)\). If that determinant is nonzero, the
other head root is
\[
  R_*=\frac{\ell_2-R\ell_1}{\ell_1-R\ell_0}.
\]
This is also obtained immediately by substituting
\((Y-R)(Y-R_*)\) in the second moment.
The exact boundary head discriminant is \((R-R_*)^2\), while the
inner discriminant has boundary value \(c^2\).

If \(R_*\ne R\), both quadratics have distinct roots in
\(\mathbb Q[[\tau]]\) with these rational base values. This follows
from the formal simple-root recursion, because each derivative at
\(\tau=0\) is a nonzero rational root gap. The split conditions
also hold simultaneously for nonzero \(\tau\) sufficiently close
to zero in any given completion, using openness of the nonzero
square classes. Any finite set of such local neighborhoods can
be entered by a common nonzero rational \(\tau\), but that does
not give globally rational roots of either quadratic.

This is a germ at an invalid point of the regular physical
construction: an inner label equals \(0\), and a head label equals
\(R\). It does not prove a full tableau at the boundary.
Additional collision, pivot, and score guards still have to be paid
after perturbing off it. It is useful for locating any arithmetic
difficulty beyond finding a genuine rational outer split.

## Why this is not a rational parametrization

The first two head equations are affine in \(\tau\) rowwise. Their
Cramer numerators and determinant have degrees at most two, so the
denominator-cleared head discriminant has degree at most four.
The inner discriminant is
\((c-\omega\tau)^2-4\tau\), of degree at most two. If both
discriminants have the maximal degrees, are squarefree and have
disjoint roots, the simultaneous square-root cover of the
\(\tau\) line has degree four and six simple branch values.
There are two points of ramification index two above each branch
value, and no additional ramification at infinity. Riemann–Hurwitz
then gives genus three, not genus zero. These are explicit
conditional degree and regularity statements; specialized
square factors or coincidences are not excluded by this argument.

    python3 -B replay.py | diff -u exact.txt -
