# A genuinely moving separated-p fibre pays the two true penultimate equations

This continues the real width-20 pure-cubic
separated-\(p\) architecture, with chronology
\(p_1,s,p_2,t,r,\ldots\), in the
[moving fifth-gate packet](../erk12-f8-separated-p-moving-fifth-root).
Its previous fixed \(s=3\) mesh was
[proved unable to pay any late pair](../erk12-f8-separated-p-moving-late-veto).
Here both \(s\) and the actual guarded
dense-F8 forward parameter move, and
both original penultimate equations
are exactly paid at a different real
algebraic fibre. A genuinely independent
preceding-column condition fails.
**This is not an order-twelve tableau
or a tighter general stage bound.**

## Actual equations and exact root

In the normalized earlier units, \(s\)
and \(t\) vary with the precise rational
\(\nu(s,t),\tau(s,t)\) from the
[true original prefix](../erk12-f8-separated-p-prefix-gates).
The physical early labels are
\(p=1/\tau,\ t_{\rm phys}=t/\tau,\
s_{\rm phys}=s/\tau\).
The quartic nodal completion keeps
the two scalar moments, the paid true
ratio at \(s\), and the first genuine
fourth read in its exact four-by-four
solve. The remaining original fourth
read, one actual quartic root \(u\),
and the true fifth read are the same
three equations as before. Include
three more physical clocks \(x_0,x_1,x_2\)
(where \(x_i\) here denote the free
**reverse** nodes, not primal clocks)
and require the original quartic to
vanish at each. This fixes all four
distinct free real nodes without
numerical root assignment.

Put the late unshared reverse order
to \(x_2,x_0,x_1\). Thus \(J=x_0\)
is penultimate and \(L=x_1\) last.
Use actual primal clocks \(X_i=1-Y_i\)
in every forward read. The true
linear shape \(w_i=W_2(Y_i)/[Y_iQ'(Y_i)]\)
has \(w|_N=\mathcal F\), from the
original three-parameter \(RP_2\) pairing,
and kills the actual \(YP_4\).
The final exact zero fixes the scalar
multiple of \(w\) as in the
[fixed-mesh proof](../erk12-f8-separated-p-moving-late-veto).
The actual penultimate necessary and
sufficient **rank** condition is that
\[
 V=Q_\bullet(X_J)
       -\frac{(w_J/\lambda_J)}{(w_L/\lambda_L)}
                         Q_\bullet(X_L)
\]
restricted to the true \(H\) be
proportional to \(h\mapsto h(X_L)\).
On \(h=Kf,\ f\in P_3\) this is
the condition that the real forward
contact \(\Lambda_b\) and \(V\)
be proportional on \((X-X_L)P_2\),
with \(b=2/\theta\).
The verifier uses the **original** contact
with all its denominators, not a projected
root of a resultant.
It imposes both two-by-two minors
using a guarded nonzero coordinate in
each row. Hence no extraneous
rank drop at the final evaluation
substitutes for the intended condition.

The eight equations have a unique
real common zero in the given rational
cube, with approximate values
\[
 s=3.0656509234,\quad t=1.8333885571,\quad
 v=-.02964509369,\quad u=.8598287774,\quad
 b=1.4565914493 .
\]
The other three physical free nodes
are near \(0.1441363391,0.3913128265,
0.6064034092\).
The physical rough \(p\) is near
\(0.3414598505\); the physical first
unshared \(s\) is near \(1.0467967060\).
The signed rule is not an interior-only
positive quadrature.
The 8D rational cube has radius
\(10^{-60}\).
Exact outward Arb derivatives of the
original arithmetic verify center
displacement \(<10^{-91}\) and
contraction factor \(<10^{-25}\).
The actual nodes, both physical endpoint
and eight nonendpoint masses, actual
old/forward decoder pivots, and all
late normalizations are live.
The physical \(p_2,t,r\) rows genuinely
receive \(s\); the real old moment
frames and earlier independent two
donor directions are checked separately.
The guarded actual forward horizon
is \(\theta\approx1.3730686123\).

## The actual preceding direction still fails

The preceding free column at
\(x_2\) has only the last two
physical receivers.
It must therefore be paid on \(H\)
in the span of their **actual**
forward evaluation functionals.
Evaluating on the true \(H\)-kernel
reduces this to a four-by-four
determinant on the two final rows,
the original Jacobi-adjusted preceding
row, and \(\Lambda_b\).
Outward arithmetic at the isolated
root places it strictly between
\(-1.270\cdot10^{-7}\) and
\(-1.269\cdot10^{-7}\).
Thus it is not a determinant
lost by small decimal residuals.
The same fixed head and mesh fail a
penultimate true minor for every
other ordered final pair of the
remaining three labels.
These facts restrict the particular
algebraic fibre, not all moving \(s,t\)
or all \(F_8\) heads.

## Replay

Python 3, SymPy and python-flint.
Set RK_RESEARCH_DIR to the
canonical research directory.
The prefix source is pinned and should
be adjacent or supplied via RK_PREFIX_PACKET.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B physical.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
