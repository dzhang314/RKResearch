# Complementary SDIRK10: a sole terminal mask and two non-old first labels

**Scope.** Keep the real ordinary order-ten fixed-head causal
physical six-site chart, nonzero \(M\mathbf g\), no pure
length-three mean-kernel generator, and all feed, isolation,
adjoint, and nondegeneracy hypotheses of the preceding
companions. Use the complementary old family
\(b=4-a,t=0\). The terminal is the masked old label \(1\);
the first two live labels \(y,z\) and the penultimate
\(\tau\) are non-old. This chart is impossible. Other
masked terminals, old penultimate slots, and zero masks
are not included in this first part. The affine zero-scale exclusion is separate, and the later sections cover the old penultimate at terminal one and then the side-terminal mask.

## First two rows: a reusable exact split

Write \(r=a(4-a)\), \(s=(r-2)/2\),
\(Q_2=(X-a)(X-b)\), \(Q=(X-1)Q_2\), and
\(K=-X^2/2+2X-1\).
Keep \(\gamma=1/(3s)\), \(H_C=3sC\), and
\(\mu=J-I\). In particular the signed identity
\(3s\mu K+H_C K=Q\) holds, and
\(H_C(X)=(5-X)s-2(X-1)\).
For a model \(R\), let \(F_R\in\mathcal P_2\)
interpolate \(R(i)/g_i\) on the old labels, and
let \(U_R=(KF_R-R)/Q\).
The previous corrected pure vector construction gives
\(\mathbf W_R=\mathbf v-ER+u\,EF_R\) on the old-null
pure mean line. Put
\(B_R(X)=C(X)U_R(X)/\gamma-F_R(X)\).
At the first non-old row, \(V_y=\gamma Q(y)/C(y)\ne0\)
and \(Z_y=-V_y\). For any input whose mean vanishes there,
\(W_{R,y}/V_y=B_R(y)\).

For the model \(R=J(XK)\), direct polynomial arithmetic gives
\[
 s F_R=\frac{3(r+2)X^2-4(r+2)X+2r}{24},\qquad
 s U_R=-\frac{3X-1}{12},\qquad B_R(X)+X=\frac14 .
\]
The replay verifies these identities exactly, including
the sign relating \(C\) and \(\gamma\). The paid primitive
of \(X\mathbf V\) therefore has corrected mean
\(-\mathbf Z/4\): at the first row its corrected value
is \(V_y(y+B_R(y))\).
At the second row, the only earlier strict tap gives
\[
 (SX\mathbf V)_z=(z-yC(z))V_z+y\gamma Q(z),\qquad
 Z_z=-[1+(z-y-2)C(z)]V_z+(z-y-2)\gamma Q(z).
\]
Substitution in that same corrected-mean identity factors
to
\[
 (3y-2z-1)\,[C(z)V_z-\gamma Q(z)]=0.
\]
This split works in the complementary family regardless of
terminal, penultimate, or masks. Either \(z=(3y-1)/2\),
or the second strict tap is zero. In the latter case
\((S\mathbf V)_z=V_z\), so \(C(z)\ne0\),
\(V_z=\gamma Q(z)/C(z)\), and \(Z_z=-V_z\).
The normalized terminal input then requires
\(B_{R_T}(z)=B_{R_T}(y)\).

For any fixed quartic \(R\), the complementary
\(sF_R=\operatorname{rem}_Q R+R(1)Q_2\) is affine in \(r\).
The quotient \(sU_R\) is independent of \(r\), as seen
from its \(X^4\) and \(X^3\) numerator coefficients.
The polynomial \(sB_R=H_C(sU_R)-sF_R\) is therefore
affine in \(r\). At formal \(r=2\), \(s=0\), \(K=-Q_2/2\)
and \(H_C=-2(X-1)\); the quotient identity forces it
to vanish. Thus \(B_R\) is independent of \(r\).
With \(T=1\), its terminal coefficients are fixed
throughout this chart.

## The penultimate mask calibration

The normalized penultimate input has zero mean at mask
\(1\), so its pure kernel coefficient is zero. Its model
vanishes at \(a,b\), hence has form \(Q_2 H\).
The difference between that model's evaluation and the
actual mean is a quadratic multiple of \(u\), vanishing
at the old \(a,b\). The old value at \(1\) calibrates it.
In particular \(H(1)\ne0\): otherwise the multiple is
zero, and the nonzero penultimate mean would be the
literal evaluation of a quartic vanishing at the five
other live labels. Rescale \(H\) to have \(H(1)=1\).
At either early non-old clock \(x\) this gives
\(u_x=H(x)/2\).

For the remaining computations shift \(v=X-1\),
\(Y=y-1\), \(Z=z-1\), and \(\theta=\tau-1\).
Write \(H=1+h_1v+h_2v^2\). The first calibration becomes
\[
 H_C(Y)(h_1+Yh_2)=t(Y),\qquad
 H_C(Y)=4s-(s+2)Y,\qquad t(Y)=sY^2-6sY+4s+2,
\]
where \(H_C(Y)\) is the shifted polynomial.
The primitive defect at the mask gives
\(\Delta_1(Q_2 H)=0\): the primitive of a normalized
penultimate mean changes only the terminal coordinate.
Let \(d_i=\mathcal M(v(J-I)(Q_2 v^i))\) for \(0\le i\le2\);
then \(d_0+d_1h_1+d_2h_2=0\).
All moments below use this same sealed functional and
\(J\) still integrates from the original clock zero.

## Zero second tap

The two initial calibrations now hold at both \(Y,Z\).
The polynomial
\[
 f(v)=H_C(v)(h_1+h_2v)-t(v)
\]
has both roots. If \(\beta_1,\beta_2\) are the coefficients
of \(v,v^2\) in \(B_{R_1}\), its quadratic coefficient
\(\beta_2\) separates on the sealed model. Since the
terminal equality fixes \(Y+Z=-\beta_1/\beta_2\),
the coefficients \(f_1,f_2\) satisfy
\(\beta_2 f_1-\beta_1 f_2=0\), including if \(f\) vanishes.
This is linear in \(h_1,h_2\).
Together with the \(d_i\) row it reconstructs the
coefficients as ratios of polynomials of degree at most
two in \(r\). On the two determinant-zero boxes, the
Cramer numerators prove inconsistency.

Otherwise let \(H^h\) denote the scaled polynomial from
the two linear rows, \(m_j=\mathcal M(v^j Q_2 H^h)\)
for \(j=0,1,2\), and let \(f^h\) be the correspondingly
scaled \(f\). The first three penultimate moment rows
imply \(m_0m_2-m_1^2=0\) and \(\theta=m_1/m_0\).
This variance has degree six in \(r\); its six exact real
boxes all fail the scalar condition
\[
 \mathcal M(Q(m_0 v-m_1)f^h)=0.
\]
For nonzero \(f^h\) this is scalar precision because
\(f^h\) is a multiple of the two-root hull; for zero
\(f^h\) the condition still holds. The six cut margins
exceed \(2^{10}\), and the two singular consistency
margins exceed \(2^6\).

## Linked second clock

Now \(Z=cY,\ c=3/2\). Put
\(A_j=\mathcal M(v^j Q_2)\),
\[
 a_j=H_C(Y)A_j+t(Y)A_{j+1},\quad
 b_j=A_{j+2}-Y A_{j+1},\quad
 U=b_1-Zb_0,\quad W=b_2-Zb_1.
\]
Scalar precision gives \(\theta=W/U\), with
\(U=D_\tau\ne0\).
Write \(H=(H_C(Y)+t(Y)v)/H_C(Y)+h_2v(v-Y)\).
The penultimate moment rows give
\[
 h_2=-\frac{a_1-\theta a_0}{H_C(Y)(b_1-\theta b_0)} ,
\]
whose last factor is \(D_z\ne0\).
They also give \(\mathcal M((v-\theta)Q_2 H(v-Z))=0\).
The \(h_2\) contribution to this last equation cancels
by scalar precision. Put
\[
 A_1'=a_1-Za_0,\quad A_2'=a_2-Za_1,\quad
 D=d_2-Yd_1,\quad E=d_0H_C(Y)+d_1t(Y).
\]
The two polynomial cuts, before any division in \(D\), are
\[
 \Theta=W A_1'-U A_2',\qquad
 L=E(b_1U-b_0W)-D(a_1U-a_0W).
\]
The first is of bidegree at most \((3,4)\) in \((r,Y)\).
For example, write each \(a_i b_j-a_j b_i\) before
multiplying by powers of \(Z\); the terms \(tY\) cancel,
so each such bracket has \(Y\)-degree at most two.
The second has bidegree at most \((4,4)\).
Its leading \(Y\)-coefficient equals \(d_1/c\) times
that of \(\Theta\), as verified over a formal moment
sequence. Replace \(L=0\) by \(cL-d_1\Theta=0\),
of \(Y\)-degree at most three. This removes the
shared padded root at infinity exactly.

The padded quartic-cubic determinant has degree 25 in \(r\).
It is divisible by \(r^3+9r^2-72r+84\), since at each
root the value \(Y=4s/(s+2)\) has \(H_C(Y)=t(Y)=0\),
forcing both polynomial rows zero. The cubic is squarefree
and coprime to \(s+2\). The associated value of \(Y\)
is forbidden by the first calibration, but that alone
would not rule out other \(Y\)'s at one of those \(r\)'s.
To justify saturation, the replay separates the quotient
resultant and the cubic's derivative on all three real
cubic root boxes, so each is a simple zero of the
original determinant. Two distinct finite common roots
would give independent evaluation vectors in the
Sylvester matrix kernel, making all cofactors, and
hence the determinant derivative, zero. Therefore the
known forbidden \(Y\) is the only finite common root
at each of these three \(r\)'s.

The degree-22 quotient has twenty exact real \(r\) boxes.
Before recovering \(H\), compare the two equations in
the nonzero vector \((U,W)\): their two-by-two
matrix must be singular. The resulting cut, also
valid at any numerical denominator failure, is
\[
 D(a_1^2-a_0 a_2)+E(A_2'b_0-A_1'b_1)=0 .
\]
This excludes four lifted boxes by more than \(2^6\).
The other sixteen lift with all denominator guards
and fail the actual second terminal pure-line equation
\[
 [F_{R_1}(z)+ B_{R_1}(y)A_z]V_z
   -Q(z)[U_{R_1}(z)+B_{R_1}(y)\gamma(z-y-2)]=0,
 \qquad A_z=1+(z-y-2)C(z),
\]
by more than \(2^7\).
No strict taps, forward tableau fits, or parameter
scans are used.

## Separate affine \(\gamma=0\) corollary

Retain the same fixed-head no-paid-kernel ingress, but
use the affine old family with \(\gamma=0\),
two non-old initial labels, and any old terminal.
This forces \(a=2,b=3,K=X/2\) or
\(a=3,b=5,K=1/2\); the unique root of \(C\) is old.
The identity \(S\mathbf V=(I-C)\mathbf V\) therefore
forces \(V_y=V_z=Z_y=Z_z=0\) by causality.
In particular the corrected terminal mean vanishes on
both early rows, so \(Q U_{R_T}=KF_{R_T}-R_T\)
vanishes at both non-old clocks. The affine quotient
is identically zero, making \(R_T\) of degree at most
three. The six old-terminal leading quartic coefficients
separate by more than one. This argument does not assume
a mask or any penultimate placement.

Run the sibling `sdirk16-nonsparse-masked-one-two-fresh.py`
with assertions enabled. These are exact real chart
exclusions, not Lean proofs or a global stage bound.


## Masked terminal 1 and an old penultimate label

This companion retains the same real fixed-head order-ten
complementary chart and no-paid-length-three-kernel
hypotheses. The terminal is the single masked old label
\(1\); the first two live labels \(y,z\) are non-old.
Here the penultimate \(\tau\) is old. It is impossible.
The preceding companion treated non-old \(\tau\), so
together these exhaust the penultimate slots for this
particular masked terminal. No conclusion is asserted
for other terminal masks or zero masks here.

### The scaled penultimate model

Rename \(\tau=a\), \(b=4-a\). This relabels the two
non-1 old values only after the complementary physical
relations have been derived; the formulas below are
symmetric in those two old labels. The penultimate
normalized input has no pure kernel coefficient because
it has zero mean at the mask \(1\). Therefore its model
\(R_a+\eta V_1\) vanishes at unmasked \(b\), where its
mean is also zero. The replay covers the four real roots
of \(V_1(b)\) and separates \(R_a(b)\) on each, excluding
those otherwise singular frames. Away from them, use
the scaled penultimate model
\[
 P=V_1(b)R_a-R_a(b)V_1.
\]
Its corrected pure mean \(\mathbf W_P\) is identically
zero, since with zero pure kernel coefficient the
old-null correction is a quadratic multiple of
\(\mathbf g\) vanishing on all three nonzero old defects.
At the first live label it follows that \(B_P(y)=0\).
If the second strict tap is zero, the second row has
the first-row calibration as well and \(B_P(z)=0\).
The shared complementary identities show that \(B_P\)
is quadratic with coefficients linear in those of \(P\)
and no separate dependence on \(r=a(4-a)\).

### Scalar completion without the last non-old clock

Use \(v=X-1,\ Y=y-1,\ Z=z-1\), and let \(w\) be the
third non-old label, with shifted coordinate \(W\).
Here \(Q_2=(X-a)(X-b)\), \(Q=vQ_2\),
\(K=-X^2/2+2X-1\), \(s=(r-2)/2\), and
\(H_C(v)=4s-(s+2)v\).
Put \(\mu^\#(v)=3s(J-I)K(v+1)=vQ_2(v+1)-H_C(v)K(v+1)\).
Let \(m_i=\mathcal M(v^iQ_2)\) and
\[
 L=m_2-(Y+Z)m_1+YZm_0,\quad
 U=m_3-(Y+Z)m_2+YZm_1,\quad
 W^h=m_4-(Y+Z)m_3+YZm_2.
\]
Scalar precision is \(WU=W^h\).
The old-hull cardinal formulas imply \(U=D_w\ne0\),
and if
\[
 \Omega(t)=\mathcal M(vQ(v-t))^2
       -\mathcal M(Q(v-t))\,\mathcal M(v^2Q(v-t)),
 \qquad D^h=U^2-W^h L,
\]
then \(UD_y=\Omega(Z),\ UD_z=\Omega(Y),\
UD_1=D^h\). The last equality holds because
\(\mathcal M(vQ_2(v-Y)(v-Z))=U\). Since \(1\) is
masked, \(\lambda=D_1/2\). Thus the first live
calibration \(u_y=-\mu^\#(Y)/H_C(Y)\) gives
\[
 2\Omega(Z)\mu^\#(Y)+H_C(Y)D^h=0. \tag{1}
\]
The second mean, when needed, is
\(u_z=D^h/(2\Omega(Y))\).
These are scalar and first-row conditions only.

### The two shared second-row branches

If the second strict tap is zero, the preceding companion
shows that \(B_{R_1}(y)=B_{R_1}(z)\) and therefore
\(Y+Z=-\beta_1/\beta_2\), using the shifted coefficients
of \(B_{R_1}\). The quadratic \(B_P\) has two distinct
roots \(Y,Z\), unless it vanishes identically.
Either way its linear and quadratic coefficients satisfy
\(B_{P,1}-(\beta_1/\beta_2)B_{P,2}=0\).
The replay covers the four old-parameter boxes, separates
the quadratic coefficient on each box, and lifts both
orders of its two roots. All eight ordered values fail
(1) with margin greater than \(1/64\).

Otherwise use the linked branch \(Z=3Y/2\).
The scalar row (1) is a polynomial of degree at most
five in \(Y\) and degree at most six in \(a\).
It vanishes identically at \(Y=0\): then
\(D^h=\Omega(0)\), \(\mu^\#(0)=-2s\),
and \(H_C(0)=4s\). This corresponds to the
forbidden first label \(y=1\). Divide the exact factor
\(Y\) and take the padded resultant with the
quadratic \(B_P(y)\). Its degree is 36 in \(a\).

The cubic \(-a^3+3a^2+6a-14\) divides the
resultant. Its real roots have \(C(b)=0\),
so \(Y=b-1\) is an exact common root:
\(P(b)=0\) gives \(F_P(b)=0\), and
\(Q(b)=0\) forces \(\mu^\#(b-1)=0\).
This colliding first label is forbidden. The replay
separates the derivative of the cubic and the reduced
resultant on all three root boxes. Thus the original
determinant has a simple zero at each such parameter;
a second different common root would give two independent
evaluation vectors in the Sylvester kernel and a zero
determinant derivative. The exact division discards no
other finite first label.

The reduced resultant has 27 real parameter boxes and
27 surviving live lifts. They all fail the terminal's
actual second-row identity, not a repeated penultimate
moment. In the shared notation let
\(h=3s\), \(\bar F=sF_{R_1}\), \(\bar U=sU_{R_1}\),
\(b_T=H_C(Y)\bar U(y)-\bar F(y)\) and
\(A^h=h+(z-y-2)H_C(Z)\). The cleared cut is
\[
 [h\bar F(z)+b_T A^h]\,[2\Omega(Y)K(z)-D^h]
 -2\Omega(Y)Q(z)\,[h\bar U(z)+b_T(z-y-2)]=0.
\]
It follows from proportionality of the corrected
terminal mean to the commutator line at the second
row, with scalar-completed \(u_z\).
All 27 cuts separate by more than 64. No penultimate
normalization at an unknown clock or strict tap
reconstruction is used.

Run `sdirk16-nonsparse-masked-one-old-penultimate.py`
with assertions enabled. It shares the previous companion's
shifted moments, terminal provider, and symbolic sign
guards. This is an exact directed chart exclusion,
not a Lean certificate or a new global stage bound.

## Side-terminal mask after two non-old first labels

**Scope.** Keep the real ordinary order-ten fixed-head causal
physical six-site chart with nonzero \(M\mathbf g\), no
paid length-three pure mean kernel, and the existing exact
feed, isolation, adjoint, and nondegeneracy assumptions.
Use the complementary family \(b=4-a,t=0\). The first
two live labels \(y,z\) are non-old. The old terminal is
the sole mask, and is outside label \(1\). This companion
excludes either penultimate type. It makes no claim about
zero masks, affine old families, or a global width-16 bound.

By symmetry of the already derived complementary identities,
call the terminal \(a\) and the other side label \(b\).
Set \(r=ab\), \(s=(r-2)/2=g_a=g_b\), \(K=-X^2/2+2X-1\),
\(Q_T=(X-1)(X-b)\), \(Q=(X-a)Q_T\), \(h=3s\), and
\(H_C=h C\). The signs are the complementary ones:
\(\gamma=1/h\) and \(h\mu K+H_C K=Q\).
The symbolic guards reuse the terminal-1 proof of these
identities and of the paid second-row split:
either \(z=(3y-1)/2\), or the second strict tap is zero.

For a fixed quartic model \(R\), write \(F_R\) for the
old interpolation of \(R(i)/g_i\) and \(U_R=(KF_R-R)/Q\).
The complementary identity \(B_R(X)=H_C(X)U_R(X)-F_R(X)\)
is quadratic and linear in \(R\), with no separate
dependence on \(r\). In the no-second-tap branch both
early rows have the first-row calibration, so the
terminal corrected line gives \(B_{R_a}(y)=B_{R_a}(z)\).
Writing \(\beta_1,\beta_2\) for the two coefficients
of \(X,X^2\) in \(B_{R_a}\), this is
\(\beta_1+\beta_2(y+z)=0\).

### Scalar completion and a short first-mask cut

Let \(w\) be the third non-old label, and write
\[
 U=\mathcal M(Q(X-y)(X-z)),\qquad
 W=\mathcal M(XQ(X-y)(X-z)).
\]
Scalar precision gives \(wU=W\), with \(U=D_w\ne0\).
For \(m_j=\mathcal M(X^j Q_T(X-z))\), set
\[
 \mathcal A=m_1^2-m_0m_2,\qquad
 \mathcal B=m_1m_2-m_0m_3,\qquad
 \mathcal C=m_2^2-m_1m_3.
\]
Then
\[
 N=U m_1-W m_0=\mathcal B-(a+y)\mathcal A,\quad
 \Omega(z)=UD_y=\mathcal C-a\mathcal B+a^2\mathcal A,\quad
 UD_a-\Omega(z)=(a-y)N.
\]
The same scalar completion gives \(UD_z=\Omega(y)\).
Because \(a\) is masked, \(\lambda=sD_a\).
The first calibration is \(u_y=-h\mu K(y)/H_C(y)\).
Clearing yields \(sH_C(y)UD_a+h\mu K(y)\Omega(z)=0\).
Now \(y-a\ne0,\ s\ne0\) and
\(Q_T(y)-H_C(y)K[y,a]=s(5-y)(y-b)/2\), with
\(K[y,a]\) the ordinary divided difference. Divide the
exact factors to obtain the first necessary mask cut
\[
 M_a(y,z)=\frac{(5-y)(y-b)}2\,\Omega(z)-H_C(y) N=0. \tag{1}
\]
This applies without knowing whether \(w\) is the
penultimate or an earlier label.

Substitution of the covariance expressions for \(N,\Omega\)
gives the coefficients of \((\mathcal C,\mathcal B,\mathcal A)\)
in (1), respectively,
\[
 \frac{(5-y)(y+a-4)}2,\quad
 2(y-1)-\frac{(5-y)(ay-2)}2,\quad
 (5-y)(2ay-a-y)-2(y-1)(a+y).
\]
Thus at \(z=(3y-1)/2\) the bidegree of (1) is at most
\((3,4)\) in \((a,y)\), not the larger degree of the
uncancelled expression. This is a polynomial identity
independent of the head moments, checked symbolically.

Both linked branches ultimately test the paid terminal
second row. In that row, with \(A_z=1+(z-y-2)C(z)\),
\[
 [F_{R_a}(z)+B_{R_a}(y)A_z]V_z
     -Q(z)[U_{R_a}(z)+B_{R_a}(y)\gamma(z-y-2)]=0. \tag{2}
\]
Use \(u_z=u_y\Omega(z)/\Omega(y)\), \(V_z=K(z)-u_z\),
to clear all remaining denominators in this cut. The
first two physical labels are distinct and non-old; all
pivots used in deriving (1) and (2) are either nonzero
by this physical ingress or cleared before evaluation.

### Old penultimate: two finite linked projections

Let \(\tau\) be \(1\) or \(b\), and \(d\) the other among
these two old labels. The penultimate input has no
pure mean-kernel coefficient because its mean at mask
\(a\) is zero. Hence its model vanishes at unmasked
\(d\). The necessary model up to a nonzero scale is
\[
 P=V_a(d) R_\tau-R_\tau(d)V_a .
\]
All five and one real zeros of \(V_a(d)\) in the two
orientations are inconsistent with \(R_\tau(d)=0\).
For this scaled model the corrected pure mean is
identically zero; in particular \(B_P(y)=0\).

In the zero-tap branch \(B_P(z)=0\) too. The two
quadratics \(B_P,B_{R_a}\) must then agree on the
sum of their roots: use the denominator-free
coefficient determinant in their linear and quadratic
coefficients. Cover its five and three old-parameter
boxes. One negative discriminant cannot give two
distinct real early labels; the other seven boxes
give 8+6 ordered versions of (1), all separated by
more than \(1/64\).

For linked \(z\), use the padded resultant of \(B_P(y)\)
and (1), of degree 26 for \(\tau=1\) and degree 18 for
\(\tau=b\). In the first orientation the cubic
\(-a^3+3a^2+6a-14\) is an exact factor: at each root
\(C(b)=0\), and the forbidden first label \(y=b\)
annuls both rows (\(P(b)=0\)). The reduced determinant
and the cubic derivative separate on all three roots,
so these are simple original determinant zeros. A
second distinct common finite root would give two
independent evaluation vectors in the Sylvester
kernel and make the determinant derivative vanish.
No admissible root at those parameters is discarded.
The 23+16 surviving lifts all fail the cleared (2),
with margins greater than \(2\).

### Non-old penultimate: zero-tap branch

The normalized penultimate model is \(Q_T H\) up to
scale: its pure mean-kernel coefficient is zero and it
vanishes at both unmasked old labels. Normalize \(H(a)=1\).
This is possible because if \(H(a)=0\), the model
vanishes at all old labels, its pure correction vanishes
as well, and its quartic literal evaluation cannot be a
one-site nonzero mean. The old value at the mask
calibrates \(u_x=s H(x)\) at both early labels.
In particular the quotient
\[
 F(X)=\{3\mu K(X)+H_C(X)H(X)\}/(X-a)
\]
is polynomial and \(F(y)=F(z)=0\) in the zero-tap branch.
The same sum equation \(\beta_2 F_1-\beta_1 F_2=0\)
holds even if \(F=0\). The replay covers the two real
zeros of \(\beta_2\), and the nonzero \(\beta_1\) on
each already makes a zero tap impossible.

For the remaining linear equations write \(H=h_0+h_1X+h_2X^2\),
\(H_C=C_0+C_1X\), and
\(\Delta_a(G)=\mathcal M((X-a)(J-I)G)\).
Put \(d_0=\Delta_a(Q_T)\), \(e_0=\Delta_a(XQ_T)\),
\(e_1=\Delta_a(X^2Q_T)\). The three equations are
\[
 H(a)=1,\qquad d_0 h_0+e_0 h_1+e_1h_2=0,\qquad
 g_0+g_1 h_1+(a g_1+g_2')h_2=0,
\]
where
\(g_0=((9-a)\beta_2+\beta_1)/2,\ g_1=C_1\beta_2,\
g_2'=C_0\beta_2-C_1\beta_1\).
The second equation is the paid penultimate primitive row.
Let
\[
 L_3=g_1+a g_0=(5a/2-1)\beta_2+a\beta_1/2,\qquad
 G_3=aL_3+g_2'=(9a-3)\beta_2+(2a+1)\beta_1 .
\]
Then the Cramer numerator \(H^h\) has coefficients
\[
 e_0G_3-e_1L_3,\quad e_1g_0-d_0G_3,\quad d_0L_3-e_0g_0.
\]
All have degree at most five. The denominator \(H^h(a)\)
has degree at most seven. Its three real zeros are
inconsistent with the required linear normalization.
For regular parameters use \(m_j=\mathcal M(X^jQ_TH^h)\),
\(j=0,1,2\). Penultimate precision gives the degree-12
variance polynomial \(m_0m_2-m_1^2=0\) and
\(\tau=m_1/m_0\). Its eight real boxes fail
\(\mathcal M(Q(m_0X-m_1)F^h)=0\), with \(F^h\) the
scaled first calibration polynomial. This necessary
scalar equality follows because \(F^h\) is a multiple
of the two-root early hull, including if it vanishes.
The eight scalar margins exceed \(1/16\).

### Non-old penultimate: linked branch

For linked \(z\), use (1) and the condition
\[
 V_a(b)R_\tau(1)-V_a(1)R_\tau(b)=0 .
\]
Insert \(\tau=W/U\), and clear \(U^2\) using the fixed
quadratic \(R_\tau\) in the terminal coordinate.
The resulting polynomial in \(a,y\) has the exact
factor \(b-1\); divide it, since \(b\ne1\).
Call the reduced row \(E\), of bidegree at most \((8,4)\).
The naive padded quartic-quartic degree ceiling is thus
44 in \(a\). The following head identity accounts
for exactly the necessary leading-degree trim and
the two admissible-looking singular projections.

**The protected head supplies two exact nodes.**
The sealed scalar mesh contains the original reflected
clocks \(G,R,S\) and the protected hull. In the scaled
coordinate put \(\rho=R/G,\sigma=S/G\),
\(P_1=X-1\), \(H_0=(X-\rho)(X-\sigma)\).
The three sealed mesh equations give exactly
\[
 \mathcal M(P_1 H_0 X^j)=0\quad(0\le j\le2).
\]
Their degree-three successor separates by \(1/32\).
The two normalized nodes are distinct, and come from
the same sealed head used throughout the replay.

**At reciprocal \(a=\infty\).** After multiplying
the two rows by \(a^{-3}\) and \(a^{-8}\), their
leading polynomials have two distinct common
\(y\)-roots, from \(z=\rho\) and \(z=\sigma\).
For the mask row, the leading \(m_j\)'s are
\(\mathcal M(P_1(X-z)X^j)\); the preceding mesh
identities make these geometric for \(j=0,\ldots,3\)
when \(z\) is one mesh root, killing all three
covariance combinations. For the penultimate row,
the limiting \(Q\) is \(-P_1\); if \(z=\rho\),
scalar completion forces \(\tau=\sigma\), or its
leading \(U,W\) both vanish (which already kills the
cleared leading row). In the former case a nonzero
\(P_1(X-\rho)L_1\), with \(L_1\) affine, can be
chosen with \(\mathcal M((J-I)(P_1(X-\rho)L_1))=0\):
one homogeneous row on two coefficients. Its first
three moments are proportional to evaluation at
\(\sigma\) by the mesh identities. The five model
rows therefore express it as a linear combination
of \(R_\sigma\) and the \(T\)-coefficient of \(V_T\).
It vanishes at \(1\) and has zero quartic coefficient,
which is exactly the leading penultimate determinant
at infinity. The other root is symmetric.
Two distinct finite evaluation vectors in the
reciprocal Sylvester kernel make its determinant
and first derivative zero at reciprocal zero.
Thus the degree ceiling is 42 in \(a\).
The replay also checks these leading-row identities
at the two exact node enclosures before that trim.

**At \(b=\rho\) or \(b=\sigma\).** Suppose \(b=\rho\);
the other case is symmetric. Then \(Q_T=P_1(X-\rho)\),
so the normalized penultimate first moment forces
\(\tau=\sigma\): \(\mathcal M((X-\sigma)Q_TH)=0\)
for every quadratic \(H\).
The full scalar hull would be \(P_1H_0\) times a monic
cubic. Its integral cannot vanish because the first
three moments of \(P_1H_0\) vanish and its degree-three
moment separates. These two parameters are therefore
excluded independently of the projection.

Each can be removed twice from the resultant. Indeed,
at \(b=\rho\) the \(Q_T\)-moments through degree three
are geometric at \(\sigma\). In the mask row
\(\mathcal A=0,\ \mathcal C=\sigma\mathcal B\);
\(\mathcal B\) is proportional to \(\sigma-z\).
Thus this row has degree at most three in \(y\) and
vanishes at \(z=\sigma\).
The functional \(R\mapsto\mathcal M((X-\sigma)R)\)
vanishes on \(Q_T\mathcal P_2\) and on \(V_a\);
on \(R_\tau\) it gives \(\tau-\sigma\). If both old
evaluations of \(V_a\) vanish, the penultimate
determinant is zero identically. Otherwise this
functional is proportional to the penultimate
evaluation determinant, using its annihilation of
\(V_a\) and the two independent old evaluation
coordinates. The cleared row is therefore either
zero or proportional to \(U(W-\sigma U)\).
Here \(W-\sigma U\) is constant in \(y\), and \(U\)
has a factor \(\sigma-z\), by the same geometric
moments. This row has degree at most two. Hence the
two padded rows share both a finite root and the
root at infinity, giving Sylvester nullity at least
two and the asserted double factors. The argument
does not divide by \(V_a(1)\) or \(V_a(b)\).

The resulting degree-38 polynomial has 24 live lifts.
On each, use either (2) or the following rank
condition without any scalar-completion division.
Before clearing \(w\), the first-mask calibration and
second terminal corrected-line equation are both
linear equations in \(w\):
\[
 sH_C(y)D_a+h\mu K(y)D_y=0,\qquad
 [F_{R_a}(z)+B_{R_a}(y)A_z](K(z)D_z-s D_a)
    -Q(z)[U_{R_a}(z)+B_{R_a}(y)\gamma(z-y-2)]D_z=0 .
\]
Their two-by-two coefficient determinant must
vanish. Each \(D_i\) here is directly
\(\mathcal M\) of the known five-node hull with
the factor \(X-w\) retained, so both coefficient
rows are literal and no unknown division or tap
fit has occurred. In particular the eight lifts
where scalar completion itself is degenerate are
excluded by these rank cuts, not dropped.
The other sixteen fail (2). Their margins exceed
\(2^{12}\) and \(128\), respectively.

### Exact replay index

* Old \(\tau=1,b\): 5+1 leading-model guards;
  8+6 zero-tap scalar cuts; 23+16 linked terminal cuts.
* Non-old \(\tau\), zero tap: 2 sum-direction guards,
  3 singular linear systems, 8 variance-root scalar cuts.
* Non-old \(\tau\), linked: degree 44 structural pad,
  reciprocal trim to degree 42, two double finite
  factors, degree 38; 16 terminal and 8 rank cuts
  on all 24 lifted boxes.

Run the single sibling `sdirk16-nonsparse-masked-side-two-fresh.py`
with assertions enabled. It reuses the shared terminal-1
provider and the original sealed head. This is a written
exact chart exclusion, not Lean certification.
