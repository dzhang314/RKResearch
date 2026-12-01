# Fixed rational separated-p prefix: genuine real fourth gate, impossible fifth gate

Use the precisely scoped
[separated-p pure-cubic prefix](../erk12-f8-separated-p-prefix-gates)
with local \(p=1,t=2,s=3,\tau=10\),
so \(\nu=408/253\), \(z_s=27/11\).
This pins the actual first three
effective scalar clocks (\(s,p,t\) in
reverse chronology, the raw \(p\) pool
straddles \(s\)). The remaining layout
has one more shared old \(r\) and
four further unshared live labels.
The next effective receiver after \(t\)
is called \(v\): it may be \(r\),
or a genuinely earlier unshared label.
This is a **fixed-prefix** mathematical
result, not a closure of moving
\(s,t\) or a new order condition claim.

Work in local reverse clock units, so
\(\int\) runs from 0 to \(\tau=10\).
For the true scalar quadrature define
\(g_i=R_i^{-1}\) up to one common
nonzero normalization. Equivalently
\[
             g_i=\int_0^\tau
                      \frac{\Pi(Y)}{Y-y_i}\,dY ,
\]
where \(\Pi\) is the ten-node monic
polynomial including \(0,\tau\).
Indeed the true cardinal weight
is \(g_i/\Pi'(y_i)\) times a common
positive scaling; \(\Pi'(y_i)\) has
both endpoint factors as required.

## Fourth receiving equation and exact live real quadrature

The actual fourth receiving equation
holds on the enlarged prefix domain
\(W_3^*=\{f\in YP_3:f(t)=\nu f(1)\}\),
since the physical shared \(r\)
column is absent through \(r\).
At \(v\) the only previous unshared
donor is \(s\). Restrict to the kernel
of its genuine innovation
\(D_s(f)=f(s)-z_s f(1)\).
This rank-two space has the monic
\(B_0=Y(Y-1)(Y-2)(Y-3)\)
and cubic \(B_1\) interpolating
\(0,1,\nu,z_s\) on \(0,1,2,3\).
On both inputs all actual earlier
\(s\) taps at \(p,t,v\) vanish.
The exact true \(N\) interpolation
equations are
\[
        g_v I_v f
           -\sum_{i\in\{1,t,s\}}g_i\ell_i(v)I_i f=0,
                        \qquad f=B_0,B_1 ,
\]
using the quadratic cardinal
\(\ell_i\) on \(1,t,s\).

Write
\(\Pi=Y(Y-10)(Y-1)(Y-2)(Y-3)(Y-v)Q_4\)
with \(Q_4\) monic. Its two top
quadrature conditions are
\(\int\Pi=\int Y\Pi=0\).
The genuine profile at \(s\)
imposes \(z_s g_s+g_p-2\nu g_t=0\).
These three conditions and both
fourth reads are **five linear
equations** in the five coefficients
of \(Q_4\) before imposing monicity.
The exact determinant, after
removing only the three square
collision factors at \(1,2,3\)
and a scalar unit, is
\[
                  6465424 v^3-8159204 v^2
                       -28134375 v-17763750 .
\]
It is irreducible over the rationals
and has a unique simple real root
near \(3.0105429591\). At this actual
root the five-row system has rank
four and gives one unique monic
quartic over the degree-three field.
Its four roots really are real,
simple and distinct from every
previous scalar label:
\[
 1.90338207\ldots,\quad 4.63068755\ldots,\quad
 7.23370145\ldots,\quad 9.12039579\ldots .
\]
Rational outward arithmetic verifies
opposite signs in four disjoint
rational brackets and the signed
live weights, including the actual
endpoint masses. Thus the fourth
scalar gate and degree-eleven rule
are nonvacuous together, without
assuming positivity of the masses.
No full physical old-bank construction
on these particular algebraic clocks
is claimed here.

## Exact first-after-v failure at every available node

Let \(u\) be the next effective label.
If \(v=r\) is shared, the actual
domain at \(u\) is \(V\), with
\(f(v)=z_v f(1)\), and its sole
independent donor can be \(s\).
If \(v\) is unshared, \(u\) is still
at or before the actual \(r\), so
its enlarged domain is \(W_3^*\)
and its two possible donors are
\(s,v\). In either case the same
true nonzero input
\[
      f=(z_v-B_1(v))B_0+B_0(v)B_1
\]
is available and all those taps
vanish on it. Here \(B_0(v)\ne0\)
by the sorted live guards, and
\(z_v\) is the actual barycentric
affine profile, not an independent
assigned value. The genuine fifth
condition is again
\(g_u I_u f-\sum g_i\ell_i(u) I_i f=0\).

On roots \(u\) of \(Q_4\), replace
\(g_u\) by the actual polynomial
integral of the divided difference
\((\Pi(Y)-\Pi(u))/(Y-u)\).
The remainder of the fifth equation
modulo the actual \(Q_4\) is cubic
over the degree-three field and has
**gcd one** with \(Q_4\).
Thus no available distinct live
label \(u\) works, including any
position of the original old \(r\)
among these remaining labels.
This exact conclusion does not
use the value of a later tap,
any floating tolerance, or a
truncated nominal rooted frame.

## Replay

Python 3 and SymPy; no other packet
is needed for arithmetic replay.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
