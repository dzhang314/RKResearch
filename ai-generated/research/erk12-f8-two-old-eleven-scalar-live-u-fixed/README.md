# A live old-action zero at the actual u stage

This advances the [two-old-pair, eleven-site architecture](../erk12-f8-two-old-eleven-scalar-ingress)
on a boundary **not covered** by the early-noncollision guard of
the [moving old-clock proof](../erk12-f8-two-old-moving-a-s-timing):
the common old-action root is the live actual scalar site \(xu\),
where \(x=p_{\rm phys}\).
The correct highest equation at that label is the *literal* \(u\)
evaluation, not a divided expression with \(B(u)\) in the denominator.
The chronology is still \(0,a,p_1,s,p_2,u,t,r\) in local units,
before any remaining unshared scalar row. This is an exact early
prefix and a fixed-fibre next-column exclusion, **not** an ordinary
order-eleven/twelve result or a new stage bound.

## Actual old actions and the highest rank equation

Use \(p=1\) in local units, physical label \(X=xy\), and
\[
 D_0(Y)=Y(Y-1),\quad G_s(Y)=D_0(Y)(Y-s),\quad
 J_0(Y)=\frac{1+s}{3}Y^3-\frac{s}{2}Y^2-\frac14Y^4.
\]
Write \(D^\flat=D/(4a)\), \(C=P-2(s-a)D/a\) for the true
dirty and sheared pure primitive defects. Here \(D\) is the
actual \(L(Yd)\) response, \(d=LY-Y^2/2\), and \(P=LY^3-Y^4/4\).
The first \(p_1\) has nonzero actual \(d_1=a(3-2s)/(2(2s-3a))\).
Its \(a\) tap is \((d_1+1/2)/a\), and the weighted \(p\)
row is computed with the actual \(s\) tap \((1-s)/s^2\).
The second \(p_2\) is twice this pooled row minus \(p_1\),
so the individual \(p\) copies remain genuinely rough.
The old support determinant with the twins is \(2a(a-1)d_1\).
At any receiver, after solving the four true old moments on
\(0,a,p_1,p_2\), the two actions are
\[
 D^\flat(y)=\frac{y^2/2-y^3/3+\sum_j\Gamma_jD_0(y_j)}8,\qquad
 C(y)=J_0(y)+\sum_j\Gamma_jG_s(y_j).
\]
The starting values at the pooled \(p\) and actual \(s\) are
\(D_p^\flat=(1/6-(1-s)^2/s)/8\),
\(D_s^\flat=(s^2/2-s^3/3)/8\), \(C_p=J_0(1)\) and \(C_s=J_0(s)\).
These facts also follow from the raw early rows in the checker.

Let \(g_i=\int N(X)/(X-X_i)\,dX\), for the actual monic eleven-node
polynomial \(N\). As in the moving-clock proof,
\[
 g_iD_i^\flat=(1-xy_i)B(y_i),\qquad
 g_iC_i=L(y_i)B(y_i).
\]
Both \(B,L\) are affine, with \(B(y_i)=g_iD_i^\flat/(1-xy_i)\)
and \(L(y_i)=(1-xy_i)C_i/D_i^\flat\) at \(p,s\).
Set \(B(u)=0\) with \(g_u\ne0\). The real \(u\) row has the
earlier innovation \(s\) but not \(t\); since \(G_s(s)=0\),
its true \(C_u\) vanishes exactly if \(J_0(u)=0\).
Hence, with \(u\ne0\),
\[
 s=\frac{u(4-3u)}{6-4u}.
\]
At \(u=3/2\) the coefficient of \(s\) is zero but the
remaining quadratic term is nonzero, so that case does not
satisfy \(J_0(u)=0\).
For \(s=2/5\) the two nonzero possibilities are \(u=2/3,6/5\);
the \(u\leftarrow s\) tap is fixed by \(D^\flat_u=0\).
The scalar mass at \(u\) has not been set to zero.

Write \(Z=Y(Y-1)(Y-s)(Y-u)\), and let \(H_D\) be the cubic
with values \(0,D_p^\flat,D_s^\flat,0\) at \(0,1,s,u\).
Subtracting the two actual earlier innovations using \(D_0,G_s\)
gives the genuine compensated basis \(q=(Z,-4J_0,H_D)\):
the cubic interpolation of the \(C\) values is \(J_0+Z/4\).
The three corresponding original exposures at \(t\) are
\(0,-4C_t,D_t^\flat\). The compensation law follows from
\(-JD_0+\sum\Gamma_jD_0(y_j)=8D^\flat\) and
\(-JG_s+\sum\Gamma_jG_s(y_j)=C\), where \(Jq(y)=\int_0^yq\).
The original highest pure read, after subtracting the actual
spikes, has profile \(T(f)-[Y^3]f\,P\) on an original deficit \(f\).
Because \(G_s\) is monic cubic, replacing \(f\) by its compensated
\(q\) subtracts precisely \([Y^3]q\,C\), up to a dirty
term. Its cofactor-weighted dirty profile vanishes at both
\(\tau=1/x\) and \(u\). The paired quartic/mixed space leaves these
two actual evaluations on the \(RP_3\) layer as before.

Write \(T_2(Y)=(Y-1)(Y-s)\), \(v_i=g_i/B(y_i)\) for \(i=p,s,t\),
and \(\widetilde S_q\) for the affine interpolant of
\(v_i Jq(y_i)/(\tau-y_i)\) at \(p,s\).
The literal second evaluation is \(-g_uJq(u)\).
Using \(B(Y)=B'(Y-u)\) to cancel the factor in the **other**
three cubic cardinal coefficients, rank one is obtained when
\[
 v_tJq(t)-S_q^*(t)=\eta Jq(u),\qquad
 S_q^*(t)=(\tau-t)\widetilde S_q(t)
           -[Y^3]q\,L(\tau)T_2(t)/T_2(\tau).
\]
The two factors on \(Jq(u)\) are then
\[
 A_u=-g_u,\qquad
 A_1=-B'(\tau-u)T_2(\tau)\eta/T_2(t)-g_u\ell_u(\tau),
 \qquad
 \ell_u(\tau)=\frac{T_2(\tau)(\tau-t)}{T_2(u)(u-t)}.
\]
All displayed interpolants are over distinct nonzero retained
labels, and \(B\) is divided only at \(p,s,t\).

The resultant in \(t\) is the determinant of the three vectors
\(Jq(t),S_q^*(t),Jq(u)\). It has the exact factors
\(t^2(t-1)(t-s)(t-u)^2\). In particular the extra factor at \(u\)
is genuine: \(Jq(u)\) is its third column and \(q(u)=0\)
componentwise, so the derivative also vanishes there.
The characteristic-zero replay divides by all six factors in
\(\mathbb Q(x,u)[t]\) and obtains the actual noncollision solution
\[
 t=\frac{18xu^4-72xu^3+100xu^2-48xu+
               13u^3-48u^2+58u-24}{4xu(u-2)(u-1)}.
\]
Only the guarded distinct-label branch is used. At \(u=2/3,6/5\)
the solutions specialize to \(-(36x+19)/(8x)\) and
\((36x+55)/(40x)\), respectively. The original three equations
are checked again at the fixed solution below, not inferred
from the determinant alone.

## Exact fixed r mesh, with a separate sixth veto

Take \(x=1/4,\ s=2/5,\ u=6/5,\ t=32/5\) locally. Put
\(E_4(X)=\prod_{i=p,s,u,t}(X-X_i)\), \(K=X(X-1)\), and
\(N=(X-r)E_4KW\), with \(r\) now physical and \(W\) a monic
quartic for the remaining four interior or exterior labels.
The two original fourth compatibility equations at \(r\) are
\[
 \int_0^1
 \left[Jq_i-\frac{\Xi_t(q_i)}{Z(t)}JZ\right](X/x)
 KW\,dX=0\quad(i=1,2),
 \qquad \Xi_t=(Z(t),-4J_0(t)+4C_t,H_D(t)-D_t^\flat).
\]
The actual \(r\leftarrow t\) tap pays the \(Z\) read. This is
the five-node divided-difference identity: degree five
interpolation differs from the primitive by a constant
times \(E_5\), and \(\int N=0\).
The two displayed conditions, \(\int N=0\), \(B(u)=0\), and
\(g_t=v_tB(t)\) are five homogeneous linear rows on the
coefficients of \(W\). The first two are independent of \(r\)
and the last three affine in \(r\). Their determinant has
degree at most three. The exact monic eliminant is
\[
 r^3-\frac{8798408341}{10751416070}r^2+
      \frac{289380000}{1075141607}r-
      \frac{49701600}{1075141607}.
\]
It is irreducible with one real root near \(0.447832476915\).
A four-row pivot is nonzero in the cubic field,
and all five originals are checked exactly there.
The four distinct real roots of \(W\) are near
\(-0.8836996604,0.5973457762,0.8089218626,0.9522038295\);
take the first as the matched old \(a_{\rm phys}\).
All eleven physical scalar labels have gaps \(>0.0477\)
and cardinal masses of both signs, with
\(\min|b_i|>1.24\cdot10^{-8}\).
The local \(r\leftarrow t\) is about \(1.34328\cdot10^{-4}\);
both \(A_1,A_u\) are nonzero. The real enclosure independently
reconstructs the eight original strict reverse rows, rank
six on the true supported old cubic data, all fourteen
lower words, and all sixteen original fourth \(r\) and
highest-annihilator comparisons. The formulas and exact
field checks establish equality; the outward comparison
audits the real brackets and original row bindings.

At exactly this fixed fibre, the sixth receiver is impossible
under the same true old cubic/fourth architecture. The true
old frame on \(0,p,t,r\) has only \(s,u\) as its first
unshared innovations. Their compensated common-kernel
input is the cross product of \(\Xi_t\) and the actual
scaled \(\widehat\Xi_r=g_r\Xi_r\) in the basis \(q\).
Indeed compensation fixes an input when its two \(s,u\)
innovations are zero, and its old supported values match
its original \(t,r\) exposures. The two actual rows have rank
two here. For that input \(f_*\), all five paid values
\(g_i Jf_*(X_i/x)\) lie on a cubic, and the first remaining
unshared stage has no new independent innovation on it.
At an admissible next label \(v\), the original six-node
divided difference must therefore satisfy
\[
        \int_0^1Jf_*(X/x)K(X)\frac{W(X)}{X-v}\,dX=0 .
\]
Synthetic quotient by \(X-v\) defines the polynomial test in
\(v\) of degree at most three. Its gcd with \(W\) is exactly
one over the cubic \(r\) field. An independent reconstruction
from the original supported decoder (without using the
compensated basis to find the kernel) verifies the four
literal nonzero signs \(+,+,-,+\) in the certificate's gauge.
This veto is only at the stated fixed \(x,s,u,t,r,W\);
it says nothing about moving \(x\) or \(u\).

## Replay

Python 3, python-flint and SymPy. All executable inputs needed
are in this directory.

~~~sh
set -o pipefail
python3 -B uz_exact.py | cmp - field.log
python3 -B uz_physical.py | cmp - verify.log
SYMPY_GROUND_TYPES=flint python3 -B uz_symbolic.py | cmp - symbolic.log
SYMPY_GROUND_TYPES=flint python3 -B uz_general_symbolic.py | cmp - moving.log
sha256sum -c MANIFEST.sha256
~~~
