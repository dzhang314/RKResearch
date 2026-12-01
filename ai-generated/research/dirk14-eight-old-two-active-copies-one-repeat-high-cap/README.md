# The moving one-repeat double-active-copy frame cannot reach real order fourteen

This excludes the **whole moving frame** with twelve live late
stages, two proper active old-copy overlaps, and exactly one
proper off-label repeated once, when the *pooled* diffuse
adjoint \(\overline S\) is not zero. Keep the real regular
eight-old decoder, true \(D_0=D_1=0\) and true \(D_2\) supported
and nonzero on both actual overlaps, as in the
[distinct cap](../dirk14-eight-old-two-active-copies-distinct-cap/README.md).
The repeated proper label is different from both overlaps
and from the origin. The two repeated coefficients are
individually nonzero; their **sum may be zero**.
No sign assumption on any coefficient, range assumption on
real clocks, special overlap placement, or fourth-row pivot
division is used. This is not an unrestricted twenty-stage
result. Pure vertical \(\overline S=0\), another repeat,
a repeated overlap or origin, and different old/adjoint
frames are not covered.

The established
[one-repeat placement proof](../dirk14-eight-old-two-active-copies-lobatto-repeat-seven/README.md)
rejects equal-height pairs, repetitions second/third by signed
squares, repetitions fourth by the true next contact, and
repetitions after fifth by the distinct cap. In the only
remaining placement the first four proper off positions are
distinct, and the fifth repeats the fourth with unequal
heights. Its necessary
[polar geometry](../dirk14-eight-old-two-active-copies-polar-repeat-eight/README.md)
is valid without fixing the old overlap clocks or their taps.
Normalize its repeated label to \(1\), and write the nonzero
height amplitude as one, absorbing its scale in \(S\).
Use \(p=F(1)=R(1)\), with
\[
 H=t(1-5t+5t^2),\quad k=35/12,\quad
 F=p+(t-1)/3,\quad R=p+(t-1)/5,\quad
 C=(JH+HF)/k,\quad Jf(t)=\int_0^t f(u)\,du .
\]
The three earliest proper off labels are the distinct roots of
\(C_3=C/t\). Set \(C_*=C(t-1)\), \(\theta=-k/p\),
\(H_*=H+\theta C\). Here \(H_*\) uses the first physical
height at the repeated label. In particular
\(p\ne0,\ C_3(0)\ne0,\ C_3(1)\ne0\).
The last conditions guard \(3p-1,12p+1\), respectively.
No special choice \(p=1/8\) is assumed.

## Two true high tests before making the last three rows

Let \(v\) be the next (ninth in the prefix with both
overlaps in front) **new distinct proper off label**, \(s\)
its actual lift height at amplitude one. More generally
this is the sixth proper off position; the location of the
two intervening overlap axes does not affect the argument.
Put \(\Pi=(t-v)C_*\), the hull of the six earliest distinct
off labels including zero. Let \(L_3\) hull the remaining
three distinct off labels, and set
\[
                          M=B L_3 .
\]
All these polynomials are in the normalized coordinate.
The coefficient measure integrates each polynomial of degree
at most thirteen exactly against the uniformly rescaled
continuous scalar integral \(I\). Its three old active
labels are the roots of \(B\), including the original old
copy at \(X=1\) in physical scale.
The mask \(M\in BP_3\) vanishes at the last three off labels
and both overlap axes, regardless of actual chronology of
these axes.

At ordinary order fourteen the true \(D_6\) must kill
\(Z_7=BP_3\). On the early off rows the actual action of the
off scalar input \(t^6-\Pi\) (degree at most five) is
\(J(t^6-\Pi)+s K(t^6-\Pi)\). The action on \(\Pi\)
itself is zero by early off causality. Adding back the
two overlap taps and subtracting the exact sixth primitive
shows that the local sixth defect has the form
\(-J\Pi+s V_6\) on those rows, \(\deg V_6\le2\).
The later rows are masked by \(M\); \(M s V_6\) sums to
zero by the **true** \(S\perp BP_6\) moment. Hence \(D_6\)
requires
\[
                           I(M J\Pi)=0 .
\]
The degree tested in ordinary scalar exactness is at most
\(6+7=13\). No top scalar test beyond degree 13 is used.

The second top requirement is
\(N^\top(X^2S)\in W_7\): \(S\in W_{10}\) by the true
\(D_2\) action, two real clock pads give \(X^2S\in W_8\),
and one true transpose step gives \(W_7\).
On the two physical repeated coordinates
\((t^2-1)s\) is zero for **both** original heights.
Thus there is a degree-five polynomial \(P_5\) representing
this input on all early off taps:
\[
 \begin{aligned}
 \psi&=(v^2-1)(s-H_*(v))/C_*(v),\\
 P_5&=(t^2-1)H_*-\theta\Pi+\psi C_* .
 \end{aligned}
\]
This identity uses no pooling of unequal marked profiles
and \(C_*(v)\ne0\) by genuine separation.
On early rows the actual \(X^2s\) action is \(J P_5\)
plus \(s\) times a polynomial of degree at most two, by
adding the first actual mark \(As\) and the two true
overlap taps to the scalar action on \(P_5\).
Consequently the same mask and moment argument requires
\[
                            I(M J P_5)=0 .
\]
The largest ordinary scalar test degree here is twelve.

## Eliminate all moving scalar sites, weights and overlap clocks

The full scalar hull is \(B\Pi L_3=M\Pi\).
On its twelve numerical scalar sites, the actual grouped
coefficient is the exact cardinal integral. The moment
annihilator of \(\overline S B\) on the nine off labels is
affine cofactor over their hull's derivative (seven
moments). Its zero at the actual origin leaves a numerator
proportional to \(t\) with nonzero proportionality.
Therefore at every *nonrepeated proper off* site \(r\)
the scalar cardinal numerator is
\(\kappa_r=rU/s_r\) for a common \(U\ne0\).
The height there is live; this follows from the nonzero
cofactor and its nonzero individual stage weight.
We will not divide by the pooled weight or height at the
repeated site.

Direct exact integration of the polar polynomials gives
\[
 J\Pi(1)=J C_*(1)=J[(t^2-1)H_*](1)=0 .
\]
They also vanish at the origin by definition of \(J\).
Since the \(D_6\) test is already zero, for the second
test we can omit the term \(-\theta J\Pi\) of \(JP_5\).
Thus both repeated and origin cardinals drop out entirely.
At the three early nonrepeated sites \(r\) of \(C_3\)
use height \(H(r)\); at \(v\) use the actual \(s\).
By the degree-exact scalar rule,
for either applicable primitive \(Jf\) the masked integral is
\[
 I(M Jf)=U\left\{
 \sum_{C_3(r)=0}
     \frac{Jf(r)}{H(r)(r-1)(r-v) C_3'(r)}
   + \frac{v Jf(v)}{s C_*(v)}\right\}.
\]
Indeed \(w_r M(r)=\kappa_r/\Pi'(r)\); all others are
annihilated by \(M\) or by the two vanishing primitives.
This shows exactly why a zero total weight at the
repeat does not create an exception.

In the first sum, cardinal coefficient extraction is
the coefficient of \(t^2\) in the remainder of
\(Jf/[H(t)(t-1)(t-v)]\) modulo monic \(C_3\).
The denominator has no common root with \(C_3\)
at any allowed literal data. The exact replay uses this
division and explicitly checks its denominators against
\(p,v,v-1,3p-1,12p+1\) and \(C_3(v)\).
Multiplying by \(sC_*(v)/U\) gives the true reduced
residuals \(\mathcal D,\mathcal R\). That multiplication
is guarded and has not changed their zero sets.
For \(\mathcal D\) use \(Jf=J\Pi\); for
\(\mathcal R\) use \(Jf=J[(t^2-1)H_*]+\psi J C_*\).

## Same-height elimination rejects both branches

Independently the original two ninth marked equations give
a single compatibility \(\mathcal G=0\), obtained from
the second minus \(1\) times the first so that the new
independent repeat tap cancels. It is the actual
mark-difference formula
\[
 (v-1)\Big[E_*+sF_*+
           (s-H_*) (J C_*+sK(C_*))/C_*\Big]+b_{0*}+sB_{1*},
\]
using the exact fourth-contact update, not a fitted scalar
height. This is the moving version of the
[actual ninth equation](../dirk14-eight-old-two-active-copies-polar-repeat-nine/README.md).
The proof needs only its necessity and the literal
same-height residuals, including if its quadratic
leading coefficient vanishes.

Exact polynomial resultants in \(s\), after discarding
only the displayed collision factors, require
\[
\begin{aligned}
 0&=1176p^2+280pv-434p-35v+39,\\
 0&=(35v-39)(216p^2+120pv-114p-15v+14).
\end{aligned}
\]
The first rejects \(p=1/8\) directly, so
\(280p-35\ne0\). If \(v=39/35\) one obtains \(p=61/588\);
the actual linear \(\mathcal D=0\) forces
\(s=-2425488/153125\). At that **same** height the actual
\(\mathcal R\) equals
\(-443695363488/1608482421875\), not zero.
If the other factor vanishes, the two equations imply
\(2016p^2-504p+19=0\) and \(v=5/4-6p\).
In this irreducible quadratic field the coefficient of
\(s\) in the true \(\mathcal D\) is nonzero and it
forces \(s=3p/64-5/512\). The exact replay tests
\(\mathcal R\) at this prescribed height directly
and verifies both numerator and denominator nonzero in
the quadratic field, hence at **both** real roots.
The reported resultants alone would not reject this
leading-coefficient branch.

There is no completion of the moving one-repeat,
nonzero-pooled-\(S\) frame. This does not invalidate the
exact order-13 witness or the earlier paid local
conditions; the obstruction is in the two actual
order-14 masked requirements.

## Replay

Run python3 -B replay.py with SymPy, compare with expected.txt,
and run sha256sum -c SHA256SUMS for the frozen files.
No numerical root search or heavy native pin is used.
