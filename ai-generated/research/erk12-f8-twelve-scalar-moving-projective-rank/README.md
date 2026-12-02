# Two independent local movements of the real high projective reads

The
[exact first-grade-five mismatch anchor](../erk12-f8-twelve-scalar-late-fifth-eleven)
is not isolated as a paid reverse geometry. Keeping all original
physical fifth equations exact, both independent high projective
reads can move locally, in **either** of the two possible
orders of its remaining two cubic-tail clocks. This is an exact
Jacobian and inverse-function result. It is **not** a common zero
of the high reads, a replacement for the
[fixed-anchor veto](../erk12-f8-twelve-scalar-grade-six-contact), or
an ordinary order-twelve tableau.

Use fourteen real variables, in the order
\[
 (x,\gamma_x,a,t_1,s,u,t,H_s,H_u,H_t,k,w,t_2,t_3).
\]
The symbols \(t_1,t_2,t_3\) are **physical** scalar clocks,
whereas the earlier \(t\) is a local clock. Let \(F\)
be the nine actual low equations: the original seven
paid fifth/cardinal/first-cubic-root conditions, and the
other two actual node conditions \(W(t_2)=W(t_3)=0\).
The exact real anchor already proves all nine, not merely
a small residual. Near it clock separations, endpoint
folds, the actual determinant pivots, nonzero masses,
and nonzero old-\(L\) grade-five mismatch persist.
No extra tangent solution with colliding clocks is used.

On the first eight actual scalar receivers, let
\(V_i=(L_8(H_i),L_8(TH_i))\) for the three true high actions
\(Y^5,RY^4,Z_5\) from the grade-six contact packet,
using the low-forced physical taps. At the exact mapped
point all first components are nonzero. Define
\[
 \psi=\left(\frac{V_{2,2}}{V_{2,1}}-\frac{V_{1,2}}{V_{1,1}},
             \frac{V_{3,2}}{V_{3,1}}-\frac{V_{1,2}}{V_{1,1}}\right).
\]
These are the two actual rank-one conditions in a regular
projective chart; vanishing is equivalent to their common
line. The expressions use the genuine bare cardinal
ratios on the late nodes and the original prescribed ratios
on the first seven prescribed labels. On \(F=0\) the latter
are exactly the genuine cardinal ratios as well.
The off-solution rational extension is only used to take
a Jacobian of the true equations. No projected fifth replaces
one of the nine actual equations.

The replay outward-differentiates the original rational
formulas in all fourteen directions on the exact input root
box, including each divided pivot. For \((F,\psi)\) it
certifies a nonzero eleven-column minor in either tail order.
Using zero-based indices the two minor choices are
\((0,1,2,3,4,5,7,9,11,12,13)\) and
\((0,1,2,3,4,5,7,8,11,12,13)\), with determinant intervals
inside \((0.402,0.404)\) and \((2395,2397)\).
No NumPy, finite difference or approximate eigenvalue is used
for the certificate. This proves rank eleven; in particular
the rank of \(DF\) is exactly nine at the anchor.

The real inverse function theorem applied with the other
three variables held fixed now gives independently
prescribed small movements of the two \(\psi\) values
while holding \(F=0\) exactly. Allowing the other three
variables as well, the paid real geometry is locally
a five-dimensional manifold, on which \(\psi\) has
rank two. The two coordinates of \(\psi\) at the
particular stored point remain separated from zero.
The result does not establish how far either branch can
be continued, or whether it reaches \(\psi=0\).

## Replay

Python 3 and python-flint, with the ordinary research path
for the pinned contact packet and exact low root.
~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
