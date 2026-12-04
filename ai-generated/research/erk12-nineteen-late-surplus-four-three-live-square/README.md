# The genuine forward square removes all four ordinary inlet exceptions except at the double

**Result.** In the real ordinary ERK12 strict nineteen-stage aligned
late-surplus full-spread one-escape \((r,q)=(4,3)\) chart, retain
the genuine physical reflected half clock \(t\), its double, the
next two distinct scores \(A,B_*\), the fifth distinct nonzero
score \(tz\), and the monic complementary cubic \(\pi\) of the
[finite inlet](../erk12-nineteen-late-surplus-four-three-finite-clocks/README.md).
Then:

* The complete list of possible physical half clocks is bounded
  by **50**, the ordered inlet tuples \((t,A,B_*,T,\lambda)\) by
  **100**, and tuples including \(tz\) and its normalized reads by
  **200**. All these candidates are algebraic. These are caps, not
  counts of solutions. Actually \(t>0\).
* At **every individual nonzero third-adjoint read off the double**,
  including either of the two proper constant-failure clocks, the
  corrected ordinary score and adjoint read obey the fixed cubic ratio.
* Each proper fixed failure different from the double needs a
  \(B\)-scored, **zero** third-adjoint read *strictly before* the
  fifth-scored-clock receiver in original forward order. In original
  physical numbering such a read is at most 11. When the fixed failure
  is also different from the secondary adjoint's own clock, it is
  an original nonzero-output, pure-six-zero stage. No five-stage
  effective tableau, or signed-weight positivity, is inferred.

## 1. Use the square, not a restriction on the numerical clock

Write \(v\) for the original ordinary score row, \(B=v+2d\) its
compensation, \(d\) the normalized one-clock second adjoint, and
\(g\) the normalized third adjoint. Let \(w\) be the genuine forward
pure cubic head \(A(Ac-c^2/2)\) rescaled by a scalar so that its
numerical square coefficient in physical reflected \(x=1-c\) is the
monic \(\pi\). Thus
\[
            u_1=w^2-\pi(x)w\in U,\qquad
            v\odot u_1\in K,\qquad v\odot w=Tg+\mu d .
\]
The first two assertions are the true grade-six square and \(vU\subset K\);
the last assertion is the
[forced-rank consequence](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md)
for the ordinary score. This \(T\ne0\) is exactly the previous fixed
cubic coupling, by monic normalization of \(w\). In particular it
is not a newly fitted constant.

If the physical \(d\)-clock is the double, every off-double site has
\(d=0\) and local \(K=0\). Otherwise on the \(d\)-clock its local
\(K\) is the line of \(d\), and \(w=w_{18}\) on the support of \(d\):
indeed \(d\odot w\) is a localized row in
\(W=\operatorname{Ann}E_6\) by \(2+3+6=11\).
Since \(v_{18}=-2d_{18}\ne0,\ g_{18}=0\), the \(d\)-term
cancels exactly in \(B\odot w=Tg\).
Also \(u_1=w_{18}^2-\pi(1-c_{18})w_{18}\) is constant on the
\(d\)-support, so \(B\odot u_1\) on that fibre is still a multiple
of \(d\). Its physical 18th entry is zero since \(B_{18}=0\);
hence the entire multiple vanishes. All other off-double \(K\)
fibres are zero, requiring no such correction. Therefore *on every
coordinate off the double*, without exceptions at either failure
or endpoint,
\[
             B_iw_i=Tg_i,\qquad B_iw_i(w_i-\pi(x_i))=0.           \tag{1}
\]
In particular \(g_i\ne0\) implies \(B_i\ne0\), \(w_i=\pi(x_i)\ne0\)
and \(B_i\pi(x_i)=Tg_i\). The other possibility is a nonzero
corrected ordinary score with zero \(w_i,g_i\); it is **not**
discarded as though the cubic ratio held there too.

## 2. Smaller explicit finite sets

The earned reads at normalized clocks \(1,a=A/t,b=B_*/t,z\)
all have \(g_i B_i\ne0\). The last read and its ratio are the
[fifth-clock theorem](../erk12-nineteen-late-surplus-four-three-fifth-scored-clock/README.md).
All four are off the double. Thus the old "regular" half and two
new-clock equations in fact always hold:
\[
 T=-4\pi(t),\qquad
 H_t(X)=t^3\pi(X)+\pi(t)X^2(X-2t),\qquad
                       H_t(t)=H_t(A)=H_t(B_*)=0 .                \tag{2}
\]
Here \(H_t(0)=t^3\pi(0)\ne0\). Having three distinct known
roots, \(H_t\) necessarily has degree precisely three; after a
choice of \(t\) there are at most two ordered choices for the other
two distinct roots. The original reciprocal law then fixes \(\lambda\).

If \(2t\) is **not** either of the proper fixed failures \(u,v\),
its separate doubled-fibre comparison from the finite inlet gives
\(\pi(2t)\ne0,\ \lambda=T/\pi(2t)\); this uses the two genuine
independent measurements at the double, not (1).
The logarithmic derivative of \(H_t\) in (2), together with
the reciprocal law, now gives \(t\pi'(2t)+\pi(2t)=0\), exactly
as in that proof. For each of the ten fixed cubics this polynomial
has at most three roots. They are all real positive: with \(s=2t\)
the equation is \(s\pi'(s)+2\pi(s)=0\). The derivative
of \(s^2\pi(s)\) is \(s[s\pi'(s)+2\pi(s)]\), and Rolle's theorem
gives one root of the cubic in each successive interval between
0 and the three distinct positive roots of \(\pi\).
These are all its roots by its degree. If \(2t=u\) or \(v\),
then \(t=u/2\) or \(v/2>0\) instead. This exhausts all cases,
even when some other measured clock itself equals a proper failure.
Per fixed cubic there are at most \(3+2=5\) half clocks and
\(2(3+2)=10\) ordered tuples.

The fifth-clock polynomial of degree at most five,
\[
                 F(X)=T E(X)+D_2(X)\pi(tX),
\]
is nonzero as before. Now all three of \(1,a,b\) are its roots
unconditionally, and the new \(z\) must be a further root with
\(D_2(z)\ne0\). Hence at most two possibilities, not four.
Multiplying by the ten choices of cubic gives the total
bounds \(50,100,200\).

## 3. A necessary silent-adjoint predecessor of each off-double failure

The nonzero fixed residue of the ordinary comparison is important
here. In physical reflected variables the original row
\(v\pi(x)-Tg\), evaluated on the local constant at each proper
fixed failure \(y=u,v\), has value \(\omega_y\pi(y)\ne0\);
this is the [original Cauchy comparison on the local carrier](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#3-exact-rank-saturation-and-supported-comparison-row).
Replacing \(v\) by \(B\) does not alter that pool because the
localized \(d\) has zero sum. If \(y\ne2t\), (1) implies the
contribution is zero at every nonzero \(g_i\) on this fibre.
There must be some actual \(B_i\ne0,\ g_i=w_i=0\) there.
At a normalized clock \(y/t\ne0,2\), its actual
\(V_i=B_i U(y/t)\ne0,\ U(X)=X^2(X-2)^2/4\).
The first nonzero \(V\) occurs at the fifth score, where \(g\ne0\).
Thus this required silent-adjoint row must occur strictly *later*
in reverse order, or strictly *earlier* in physical forward order.

At least seven distinct physical rows precede that fifth read in
reverse order: literal terminal, the first \(d\)-pivot (where
\(B=g=0\)), first scored half, first scored double, its exceptional
repeated measurement, first \(a\), first \(b\). The exceptional
row may itself have zero \(B\), but it is distinct from the two
earlier pivots there, and precedes the first new \(a\).
Thus the fifth read occurs at physical stage 12 or earlier and the
required proper failure witness at stage 11 or earlier.

If also \(y\) is not the \(d\)-clock, \(K^y=0,\ B_i=v_i\).
For each \(u_0\in U\), \(v\odot u_0\in K\) implies \(u_{0,i}=0\).
Since \(w_i=0\), every member of \(F_6=U+w\mathcal P_3(C)\) vanishes
there. In particular, by the genuine low-order
[pure-six-zero path](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md),
this witness must be at physical 9, 10 or 11 (only 10 or 11
if \(c_6\ne c_7\)). That cited first-six/seventh-row path uses
only the true forward flags through six and the no-duplicate
floor, not the old particular fourth adjoint rank.

No unrestricted width-nineteen claim or end-to-end native Lean
certificate is made by these reductions.
