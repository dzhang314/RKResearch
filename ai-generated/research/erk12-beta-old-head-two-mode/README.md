# Two independent primitive actuators and two rank barriers on the old head

This is a scoped structural result for the original eight-row
head of the [17-stage order-eleven seed](../erk11-seventeen-double-real/README.md).
It neither excludes all two-error methods nor gives a new
stage bound. A [different 11-row head with a protected
twin](../erk12-twenty-beta-protected-twin/README.md) avoids its
two specific early defects.

## Actual second actuator

Use the original scaled, strict first eight rows, with
active clocks \(0,z,r\), and five rough zero-output sites
at physical positions \(2,\ldots,6\). Retain the original
\(B,L_*,h\) from that seed, with \(B\) supported on the
first seven. At actual child size \(n\le5\) its scaled
tape \(T(X)=h B(X/h)\) pays
\[
 T(X)F_t=X^n/n+L_*(X/h)\varepsilon_t/5 ,
\]
where the genuine old shape coefficient \(\varepsilon_t\)
vanishes for \(n<5\); it is not constant as \(t\) ranges
over size five. The literal eighth row at \(r\) is
\(T(r)\) and is pointwise honest through derivative size five.
Thus under \(L_*'(r/h)\ne0\) the actual row
\[
 J_H=\frac{h}{L_*'(r/h)}\bigl(B'(r/h)-e_r^T\bigr)
\]
reads exactly \(\varepsilon_t/5\) (differentiate the
displayed tape and subtract the actual point evaluation).
A second actual row, with the same donor support, is
\[
 J_D=[X^5]T(X)-[X^5]L_*(X/h)\,J_H.
\]
It is zero on every actual child through size four and
reads exactly \(1/5\) on **all** the size-five children.
Thus any strictly later row can prescribe its own \(H,D\),
giving actual size-six unary profiles
\(c^5+\varepsilon_t H+D\), and no lower changes.
At the original eighth row the \(J_D\) construction is
not yet available. One can instead change that row by the
earlier \([X^5]T\), implementing the coupled change
\(\delta H=[X^5]L_*(X/h)\,\delta D\); this has no effect
on the exact through-five donor table. These are two
nonlocalized independent primitive corrections, not
two copies of one coordinate spike.

## The old strict eighth row and a shared quadratic denominator

Keep the first eight unchanged, so \(D(z)=D(r)=0\) and
the old \(H(z),H(r)\) are both nonzero.
Suppose \(H=P/F,\ D=Q/F\) on the active sites, for a common
quadratic \(F\), \(\deg P,\deg Q\le7\), without a physical
pole, with independent \(H,D\). A true \(p\) supported
on these active sites would have to pay pure scalar degree
ten and kill both profiles against every power through
degree five; it would also have to kill \(H^2,HD,D^2\).
These tests are literal rooted conditions: attach one
size-five child with one of two different \(\varepsilon_t\)
and \(j\) root leaves for the linear terms, and attach
two such size-five children at size eleven for their
three quadratic products.

Define \(\Lambda(g)=\sum p_i g(c_i)/F(c_i)^2\).
The moment Gram matrix of \(\Lambda\) on
\(\mathbb R[X]_{\le7}\) is positive semidefinite of rank
six: on \(F\mathbb R[X]_{\le5}\) it is the strictly positive
\(\ell_1\) Gram, and \(P,Q\) are mutually null and orthogonal
to it. The sum is direct since a nontrivial combination
in \(F\mathbb R[X]_{\le5}\) would have zero norm in that
positive space. The kernel is therefore exactly
\(\operatorname{span}(P,Q)\).

The two-dimensional kernel has a least-degree nonzero
element \(S\) of degree at most six. If its degree is at
most five then
\(\langle XS,XS\rangle=\langle S,X^2S\rangle=0\),
so \(XS\) is in the kernel. At degree six, choose the
other kernel element monic of degree seven. The monic
\(XS\) is orthogonal to every polynomial of degree at
most six; subtracting that other degree-seven element
gives a polynomial of degree at most six with norm zero.
Again \(XS\) is in the kernel. Here positive semidefiniteness
is applied to the whole matrix, not to individual signed
physical weights. In both cases the kernel is
\(S\mathbb R[X]_{\le1}\).
Since \(H\) is nonzero at \(z,r\), \(S\) is nonzero at
both. The affine multiplier of \(Q\) would have two
distinct roots \(z,r\), contradicting independence.
For lower degree \(F\) with the corresponding numerator
budget \(\deg P,\deg Q\le5+\deg F\), the residue quotient
is already too small to accommodate two independent modes.

## A cubic ghost relation already breaks in size seven

One might release \(D(r)\) and use a shared cubic
denominator \(F\), with mode numerators of degree at most
eight, then try to keep only four rough directions by
identifying the fifth with a ghost scalar evaluation at
the old clock \(e=2h\). This fails for the **actual** rough
bank, regardless of the scalar moment construction.

Write \(W=2e_4^T+e_5^T\). The old rough deviations
\(F_t-c^{|t|-1}\mathbf1\) from all sizes through five are
supported only on the five rough positions and killed by
\(W\); multiply them by \(C\) using actual leaf additions
to obtain four independent directions through six. The
independent determinant in [check.py](check.py), before
scaling, is \(16w^2(w-2)^2(w-1)/9\); all these factors
are guarded on the old bank. But take a root with two
three-chain children. The normalized primitive of a
three-chain at rough stages 4, 5 is respectively
\(12h^3,0\), while its nominal primitive is \(8h^3\).
Thus \(W\) of this rooted derivative minus the size-seven
bush equals \(96h^6\ne0\).
Every active site is honest for this root, so this is
the fifth rough-only direction already through **size seven**.

More explicitly, if the fourteen active clocks are distinct,
the cubic denominator has no active pole, all child
primitives through four are honest there, and the actual
correction remainders from \(P,Q,XP,XQ\) span
\(\mathbb R[X]/F\), then the flats through \(n=8,9,10\)
span all projected \(M(C)/F(C)\) of degree \(\le n+2\).
Together with the five true rough directions this gives
actual ranks at least \(16,17,18\). A true nonzero
\(\Theta_{10}\) is forced to vanish on rough sites and be
a multiple of \(F(c_i)/N'(c_i)\) on the fourteen active
sites, where \(N\) is their nodal. Its active masses are
all nonzero; the shifted actual nulls thus give ranks
exactly \(16,17,18\). The
[terminal-alignment theorem](../erk12-beta-terminal-alignment/README.md)
then excludes the joint true \((p_{11},\Theta_{10})\)
if the last four physical sites are active. This last
statement requires the specified actual residue rank;
a genuine rank loss there is not covered.

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~

The independent symbolic check uses SymPy (tested with 1.14.0).
