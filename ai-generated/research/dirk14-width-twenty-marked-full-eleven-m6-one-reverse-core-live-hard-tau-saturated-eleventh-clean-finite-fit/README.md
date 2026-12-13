# Saturated hard M6 triple: finite cubic directions at the eleventh-stage clean

**Exact scope.** Keep the original real ordinary width-twenty order-fourteen
\(M_6\)-double \((e_6,\ldots,e_{11})=(13,15,17,18,19,20)\) and every
hypothesis of the [saturated hard first-clean window](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-hard-tau-saturated-first-clean-window/README.md):
one live reverse core, visible cubic, full-fourth inclusion, actual grade-eight
model origin, three different nonstandard weighted core amplitudes, and
\(z=3\). Use \(r\in(0,1)\) for the first proper clean's numerical clock and
\(i_r\) for its raw index. This theorem concerns only **\(i_r=11\)**:
there are exactly five preceding off-core dirty singleton raws on distinct
signed-live numerical labels \(x_1,\ldots,x_5\). The other nonpure raws in
the inclusive prefix are the original clean \(O\) at zero, clean \(r\),
and earlier core \(\tau_1\) at the distinct proper clock \(\tau\).
The three actual pure axes are before \(i_r\). No later physical index is
treated. We get at most three projective directions for a specified
polynomial \(S\) at each numerical \(r\); if \(r\) is the **smallest numerical
proper root**, this scope is excluded entirely.

## 1. True cropped ranks and the common degree-seven error

As in the window proof, the inclusive crop is an actual normalized
order-seven DIRK, with \(A'=A_{I,I}/r,\ b'_j=A_{i_r,j}/r\)
for \(I=\{1,\ldots,i_r\}\), and its stage flag equals the original trace
up to nonzero grade scalings. The clean diagonal \(\gamma_r=A_{i_r,i_r}\)
is nonzero. In particular \(E'_5\) is not full, since otherwise its true
\(D'_1=0\) would give \((\gamma_r/r)^2=0\) at the terminal crop coordinate.
Throughout write \(\gamma_j=A_{i_r,j}\) in unscaled coordinates. The
ordinary scalar functional \(\mathcal Q[p]=\sum_{j\in I}\gamma_jp(c_j)\)
is integration on \([0,r]\) through degree six. Its taps at the original
pure axes are zero by \(A\mathbf e_j\in F_5\) and the clean \(F_5\)-zero
value. There is no positivity assumption on the remaining taps.

Use the actual \(F_4=U_f+\mathbb Rf,\ F_5=U_f+f\mathcal P_1(C)\)
from the [anchored bands](../dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-live-visible-anchored/README.md)
(the inclusions and the true advances suffice for these equalities).
The only possible repeated nonpure numerical labels are a dirty raw
at zero and a dirty raw at \(r\). If both occur, scalar \(\mathcal P_5\)
spans all six numerical classes, and \(f,Cf\) split the two repeats:
the differences of \(f\) at zero and \(r\) are the nonzero \(P(0),P(r)\),
and \(Cf\) has zero difference at zero and nonzero difference at \(r\).
Together with the three pure axes this would make \(E'_5\) full.
Thus there is either no repeated label or exactly one endpoint repeat.

The actual \(E'_4\) has rank nine. On nonpure raws \(\mathcal P_4\)
has rank five; \(f\) is outside that scalar trace, either by the one
repeated label or because a degree-four interpolant agreeing with \(P\)
on the five different dirty labels would equal \(P\) yet vanish at
\(O,r\). Add the three pure axes. Similarly \(\mathcal P_5\) has rank
six on the nonpure raws. The span of \(f,Cf\) modulo it has rank one:
nonfullness bounds it above by one, and with a repeat the difference
already gives one. With no repeat, if both were scalar traces of degree
at most five, interpolation of \(f\) followed by multiplication by
\(X\) agrees with the interpolation of \(Cf\) at eight distinct nodes.
The degree-six comparison puts \(f\) in the degree-four trace, already
ruled out. This proves \(e'_5=10\) and earns, independently of any
conjectured new equation, a unique projective nonzero affine
\(L(X)=\alpha_0+\beta_0 X\) such that
\[
        L(c_i)f_i=R(c_i)\quad\text{on the eight nonpure raws},\qquad
        \deg R\le5.
\]
If there is a repeat at \(z\in\{0,r\}\), then \(L(z)=0\) by the
nonzero difference, so \(L\) is proportional to \(X-z\).
With \(D_5(X)=\prod_{j=1}^5(X-x_j)\), the dirty values give
\(R=LP-\lambda D_5\). Here \(\lambda\ne0\) because otherwise
\(R(0)=R(r)=0\), \(P(0)P(r)\ne0\) would force \(L=0\).
At the three true anchors, writing \(f_1=f_{\tau_1}\) and
\(p=P(\tau)\), we have
\[
 \begin{split}
 &R(0)=R(r)=0,\quad R(\tau)=L(\tau)f_1,\\
 &\lambda D_5(0)=L(0)P(0),\quad
   \lambda D_5(r)=L(r)P(r),\quad
   \lambda D_5(\tau)=L(\tau)(p-f_1).
 \end{split}
\tag{1}
\]
Since \(D_5(\tau)\ne0\) and \(f_1\ne0,p\), \(L(\tau)\) and
\(R(\tau)\) are nonzero.

There are two equivalent ways to see the paid orthogonality. For any
\(g\in\mathcal P_1\), \((Lg)(C)f\) is an actual \(F_6\) input, with
advance in \(F_7\) vanishing at \(r\). Its values on the nonpure raws
are \(gR\); pure-axis taps vanish, and \(\deg(gR)\le6\). Hence
\[
                             \int_0^r g(X)R(X)\,dX=0.
\tag{2}
\]
For the direct three-tap comparison, let \(B_y(X)=\prod_{z\in\{0,r,\tau\}\setminus\{y\}}(X-z)\),
\(B=X(X-r)(X-\tau)\), and \(\Delta_0=P(0),\Delta_r=P(r),
\Delta_\tau=p-f_1\). The three original physical taps, including the
hard cardinal scale at \(\tau_1\), are
\(\gamma_y=\int_0^r B_y P/[B_y(y)\Delta_y]\), with \(\gamma_\tau\)
denoting the tap at \(\tau_1\), not a numerical pool. Since
\(B_yD_5\) vanishes at all dirty donors and the other two anchors,
\(\lambda\mathcal Q[B_yD_5]=L(y)\int_0^r B_y P\) by (1).
This comparison never divides by \(D_5(y)\), so includes the actual
endpoint repeat. With \(\epsilon=\mathcal Q[X^7]-\int_0^r X^7\),
each \(B_yD_5\) is monic of degree seven, and it follows that
\[
                   \int_0^r B_y R
                  =\lambda\epsilon+\beta_0\int_0^r BP
                         \qquad(y=0,r,\tau).
\tag{3}
\]
This is **one common error**, not three separately adjustable ones.
With eight distinct nodes, the degree-six quadrature nullspace has
dimension one, the usual barycentric weight vector on the eight
nodes; its \(X^7\)-moment is nonzero by degree-seven interpolation.
With the one repeat the seven numerical weights are determined, and
the physical null vector is just the within-label difference. Formula
(3) is valid in both cases; it does not show the common right side is
zero. Its differences give (2).

For reference, the actual adjoints on this same scaled interval also
satisfy a rank-two reduction. Put \(Y_r=rI-C_I\),
\(\ell=A_{I,I}^\mathsf T\gamma-Y_r\gamma\) and
\(m=A_{I,I}^\mathsf T(Y_r\gamma)-Y_r^2\gamma/2\).
Exact order-seven pairing places them in
\(\operatorname{Ann}E'_5,\operatorname{Ann}E'_4\) respectively.
Here \(\ell_{i_r}=\gamma_r^2\ne0\) and \(m_{i_r}=0\).
The actual \(Y_r\ell\) annihilates \(E'_4\) and has terminal zero;
it is nonzero, since a vector supported only on clock \(r\) killing
\(1,f\) cannot be supported on its clean coordinate and at most one
dirty repeat. Thus \(\operatorname{Ann}E'_4
=\operatorname{span}(\ell,Y_r\ell)\) with terminal-zero line
\(\mathbb R Y_r\ell\). Consequently \(m=\theta Y_r\ell\) and
\(A_{I,I}^\mathsf T\ell\in\operatorname{span}(\ell,Y_r\ell)\), the latter
using the genuine \(A\)-advance of \(E'_4\). No conclusion that either
adjoint defect vanishes is used.

## 2. Five fixed samples give two small projective determinants

Write \(R=X(X-r)S\), \(\deg S\le3\). Then \(S\ne0\), and (2)
places it in the two-dimensional space orthogonal to \(\mathcal P_1\)
for \(X(r-X)\,dX\) on \([0,r]\). With \(t=2X/r-1\) a basis is
\[
                J_2(t)=t^2-\tfrac15,\qquad
                J_3(t)=t^3-\tfrac37 t .
\]
Indeed the centered weight is proportional to \(1-t^2\); the even
moments are \(4/[(2k+1)(2k+3)]\), giving the two displayed coefficients.

Use the [actual grade-seven receiving profile](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-tau-grade-eight-tail/README.md):
\(A\mathbf e_r=JK_r(\mathbf c)+u+fS_r(C)\), \(u\in U_f\),
\(\deg S_r\le3\), and \(J\) integrates from zero.
Thus \(Q_r=JK_r+P S_r\) is the polynomial of degree at most seven
giving the actual value on each of the eleven dirty singleton
coordinates. At the five before \(i_r\) the true column is zero by
causality, so \(Q_r=D_5 V_2,\ \deg V_2\le2\).
If \(y\) is any of the four roots of \(P\), then \(Q_r(y)=JK_r(y)\)
is nonzero by the [exact distinct proper-cardinal check](../dirk14-m4-zero-pool-clean-chronology/README.md)
(\(K_r=H/[(X-r)H'(r)]\), \(H=XD\)). In particular such a \(y\)
cannot be one of the five earlier dirty labels. By \(R=LP-\lambda D_5\),
\[
                  S(y)(V_2/\lambda)(y)
                            =-\frac{JK_r(y)}{y(y-r)} .
\tag{4}
\]
The same identity holds at \(y=\tau\), although \(P(\tau)\ne0\).
Indeed the actual \(A\mathbf e_r\) value at the earlier \(\tau_1\)
is zero. Its \(U_f\) entry vanishes there, so
\(S_r(\tau)=-JK_r(\tau)/f_1\), giving
\(Q_r(\tau)=JK_r(\tau)(1-p/f_1)\).
Use the last formula of (1) and \(R(\tau)=L(\tau)f_1\); cancel
the genuine nonzero \(p-f_1\) to get
\(R(\tau)(V_2/\lambda)(\tau)=-JK_r(\tau)\), as asserted.
This step uses actual chronological \(\tau_1<r\), not a fourth
dirty role or an effective quotient chronology.

The five fixed sample nodes \(y_i\) are therefore exactly the
five proper \(D\)-roots other than \(r\). Put
\(m_i=-JK_r(y_i)/[y_i(y_i-r)]\ne0\).
For \(S(X)=aJ_2(2X/r-1)+bJ_3(2X/r-1)\), put \(s_i=S(y_i)\).
The guards are \(s_i\ne0\) for all five. Under these guards, a
quadratic fit \(W(y_i)=m_i/s_i\) exists if and only if the two
\(4\times4\) determinants with rows
\((s_i,y_i s_i,y_i^2 s_i,m_i)\) vanish, on
\(\{1,2,3,4\}\) and \(\{1,2,3,5\}\), respectively.
The first three distinct nodes determine the unique quadratic.
Both determinants are homogeneous cubics in \(a,b\), with no
division by either projective coordinate. No allowed multiple root
or projective direction is removed except by a displayed guard.

Both cubics are nonzero. We prove only nonidentity, not an arithmetic
test of surviving directions. At a place above \(3\) in the splitting
field of the fixed \(D\), normalize \(v(3)=1\). For a proper root \(y\)
write \(\zeta_y=2y-1\); by the exact centered expression in the window
proof, \(U=\zeta_y^{-2}\) is a root of
\(-5U^3+135U^2-495U+429\). This cubic is Eisenstein at \(3\);
all such \(U\) have valuation \(1/3\). For two distinct \(U\)'s the
difference has valuation \(5/6\): shift the cubic at one root,
divide by the shift variable, and use coefficient valuations \(0\),
\(4/3\), \(5/3\) in descending degree. The linear coefficient is
\(135-15U\); the constant is \(-15U^2+270U-495\), both with unique
least-valuation terms. For the shifted quadratic a valuation
smaller than \(5/6\) gives a unique least quadratic term, and one
larger gives a unique least constant term, proving the claim.
For distinct squares, apply this to
\(\zeta_y^{-1}\pm\zeta_r^{-1}\): the product has valuation \(5/6\)
and the smaller valuation is \(1/6\), since their sum is twice a
reciprocal of that valuation. Dividing by the product of
reciprocals gives valuations \(-1/6\) and \(1/3\) for
\(\zeta_y\pm\zeta_r\). An exact opposite pair has zero sum and
poses no extra branch.

Thus \(\zeta_y/\zeta_r\), and also \(y/r\), reduce to \(+1\) or
\(-1\), exactly three roots in each sign class including \(r\):
the three opposite centered pairs each contribute one to either
class. For a minus-class root \(y\), \(v(y/r+1)=1/6\) by
\((2+\zeta_y+\zeta_r)/(1+\zeta_r)\), also for the exact opposite.
Consequently \(t_y=2y/r-1\) has valuation \(1/6\) there, while it
reduces to \(1\) in the plus class. The ratio \(J_3(t_y)/J_2(t_y)\)
has valuation \(1/2\) in the minus class and zero in the plus class;
the denominator is a unit in both. For two distinct plus-class
parameters \(t,t'\), their ratios are different: the numerator of
the difference is \(t-t'\) times
\[
 t^2t'^2-\tfrac15(t^2+tt'+t'^2)+\tfrac37tt'+\tfrac3{35},
\]
a unit reducing to \(1\). It follows that every plus-class sample
has a unique zero of its linear form \(s_i\) in the projective line
among all five samples. Every four-node subset contains at least
one plus-class sample (there are two after removing \(r\)).
Evaluate its determinant at that unique zero: expansion in the
sample row leaves the nonzero \(m_i\), the three other nonzero
\(s_j\)'s, and a nonzero three-node Vandermonde. This proves
nonidentity over the fixed coefficient field. No valuation of
unknown real tableau coefficients is involved. There are at most
three common projective directions per fixed numerical \(r\);
the two guarded tests in fact depend on \(r\) and the other five
proper roots, not on the designation of \(\tau\).

## 3. Separate exclusion when \(r\) is the smallest numerical proper root

Suppose all five other proper roots are strictly above \(r\).
This is a condition on the numerical role of the clean, not its
physical position. Set \(D_r=D/(X-r)\), and \(W=V_2/\lambda\).
The five equations (4), including \(\tau\), imply that
\[
       (X-r)S(X)W(X)+JK_r(X)/X=D_r(X)\,L_*(X)
\]
for an affine \(L_*\): the left side is polynomial of degree at
most six and vanishes at all five roots. Since \(S\ne0\) and is
orthogonal to degrees zero and one for the positive weight
\(X(r-X)\) on \((0,r)\), it has at least two distinct sign-changing
zeros in \((0,r)\). Otherwise multiplying by the constant or
linear polynomial whose roots are precisely its interior sign
changes gives a nonzero integral of constant sign, contradicting
orthogonality. At both zeros of \(S\) and at \(r\), the same
affine \(L_*\) must equal \(JK_r(X)/(X D_r(X))\).
The denominator \(D_r\) is nonzero throughout \([0,r]\).

After multiplying by the fixed nonzero scale \(H'(r)=rD'(r)\),
the latter function is
\[
 X\int_0^1 u\prod_{i=1}^5\frac{y_i-uX}{y_i-X}\,du .
\]
It extends to \(X=0\) and is strictly convex on \([0,r]\).
For \(0<u<1\), every factor \(1+(1-u)X/(y_i-X)\)
is positive, strictly increasing and strictly convex there.
For their product \(G_u\), \(G_u'>0\) and \(G_u''\ge0\),
so \((X G_u)''=2G_u'+XG_u''>0\); integration preserves
strict convexity. Rescaling the affine by the same fixed factor,
three distinct points of equality are impossible. Thus this
smallest-root numerical role cannot occur at raw 11, with or without
the one endpoint repeat. All other numerical roles remain subject
to the finite projection only.

This is a written scalar and filtered-rank reduction, not a role
scan, a computation of the surviving roots, or a full \(M_6\)
exclusion.
