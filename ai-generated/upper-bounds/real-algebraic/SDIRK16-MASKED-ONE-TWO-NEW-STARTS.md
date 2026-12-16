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

## Affine sole terminal mask: singular Hankel exclusion and regular clock finiteness

Keep the fixed-head real ordinary order-ten causal physical six-site chart
with nonzero quadratic-defect mean, no pure mean-kernel generator through
length three, and its existing feed, separation, weighted-adjoint,
distinctness and nonzero-share hypotheses. Use the affine old clocks
\(1,a,b=2a-1\), with the three old defect values \(K(i)\ne0\) and the affine
old-family guards. The only mask is the old terminal \(T\), and both first
live labels \(y,z\) are non-old. Write \(w\) for the third non-old label,
so the six distinct live labels are \(1,a,b,y,z,w\).

1. If the matrix \(\mathsf H_T\) below is singular, this chart is impossible,
   with either penultimate type. No second-coefficient hypothesis is needed
   for this part.
2. If \(\mathsf H_T\) is nonsingular, the penultimate is old, and the second
   strict coefficient is nonzero, there are finitely many ordered clock
   frames under the two model guards verified below. This part does **not**
   exclude any regular fibre or prove that it is realizable. It makes no
   finiteness claim for taps or unrestricted stage counts.
3. If \(\mathsf H_T\) is nonsingular and the penultimate is non-old, the
   regular ordered clocks are finite under the affine entrance and
   nonzero old-defect guards stated below, without the old-penultimate
   leading-coefficient or second-tap guard. No regular fibre is excluded.

### Use the terminal mask before any second-row elimination

Let \(Q\) be the cubic hull of the three old labels, let \(k=K(T)\), and
write
\[
 Q_T\coloneqq Q/(X-T),\qquad
 A_j\coloneqq\mathcal M(X^jQ_T),\qquad
 \mathsf H_T\coloneqq (A_{i+j})_{i,j=0}^2.
 \tag{1}
\]
The moment functional is that of the unchanged sealed three-port head.
All pooled weights \(q_x\) are nonzero by the chart hypotheses, and the
six actual clocks are distinct, so \(D_x=q_x B_6'(x)\ne0\) at every live
clock, with \(B_6\) the full live hull. The genuine weighted identities give
\(u_x=\lambda/D_x\) with \(\lambda\ne0\). In particular the sole terminal
mask gives \(u_T=k\).

Let \(P_*=R_\tau+\eta V_T\) be the normalized actual penultimate model;
its mean is supported only at \(\tau\). It is zero at mask \(T\), which
forces its pure mean-kernel coefficient to vanish by the old-row equation
at that mask, whose kernel entry is nonzero. Consequently its exact mean
is
\[
                \mathbf v_{P_*}=EP_*-u\,EF_{P_*},
 \tag{2}
\]
where \(F_{P_*}\) interpolates \(P_*(i)/K(i)\) on the three old labels.
In particular \(P_*\) and \(F_{P_*}\) vanish at any old label other than
\(T,\tau\). This follows from (2) and the fact that those old labels are
unmasked.

When \(\tau\) is old, write \(d\) for the other old label and use the
homogeneous model
\[
             P\coloneqq V_T(d)R_\tau-R_\tau(d)V_T
                       = V_T(d)P_*.
 \tag{3}
\]
The equality follows from \(P_*(d)=0\) without dividing by \(V_T(d)\).
For this choice all identities for the normalized input hold after scaling.
For non-old \(\tau=w\) retain \(P=P_*\).

### Singular Hankel matrix: exact obstruction, not just finite clocks

The moment rule applied to (1) is supported on the four sites
\(\{T,y,z,w\}\) after the other two old factors are removed.
Indeed these matrix entries have degree at most six, covered by scalar
precision, and \(Q_T\) vanishes at precisely the omitted two old sites.
For the three-row Vandermonde \(V\) on these four distinct sites,
\(\mathsf H_T=V\operatorname{diag}(q_x Q_T(x))V^\mathsf T\).
All four diagonal entries are nonzero, since all \(q_x\ne0\) and each
site here lies off the two roots of \(Q_T\). The rank inequality
\(\operatorname{rank}(\mathsf H_T)\ge3+3-4=2\) then shows that the singular
case has a one-dimensional kernel.

Represent a nonzero kernel vector by a polynomial \(p\) of degree at
most two. The three moment rows say that \(q_x Q_T(x)p(x)\), on these four
sites, is in the kernel of their Vandermonde. That kernel is spanned
by the reciprocal derivatives of the four-site hull, by the leading
coefficient of Lagrange interpolation. Its proportionality constant
cannot be zero: otherwise \(p\) would vanish on all four sites. It follows
that \(D_x p(x)\) is one common nonzero constant. Now \(u_T=k\) gives
\[
                   u_x=k\,p(x)/p(T),\qquad x=T,y,z,w.
 \tag{4}
\]
No positivity of the four weights has been assumed.

The polynomial \(p(T)P-kpF_P\) has degree at most four, since
\(\deg P\le4\) and \(\deg p,\deg F_P\le2\).
If the penultimate is non-old, (2) and (4) yield its roots \(T,y,z\);
the other two old labels are roots of both \(P\) and \(F_P\).
It therefore vanishes identically, but (4) then makes its actual
penultimate mean zero at \(w\), a contradiction.

If the penultimate is old, its roots are \(T,y,z,w,d\) instead.
Consequently it must again vanish identically. The replay tests the
homogeneous equality for each column of the adjugate of \(\mathsf H_T\)
as \(p\). Zero columns cause no difficulty; the necessary equality holds
for every column, without a numerical division by \(p(T)\).

For \(T=1\) the Hankel determinant has degree at most six in \(a\);
for \(T=a,b\) its naive bound is three. In the latter two cases the
leading matrix is a nonzero scalar multiple of the Hankel matrix for
\(X-1\), which is singular: the same sealed head's exact mesh equations
give \(\mathcal M((X-1)(X-\rho)(X-\sigma)X^j)=0\) for \(0\le j\le2\)
at its two other scaled mesh nodes. This is the previously established
head identity in the complementary side-mask proof. Thus the two bounds
drop to two, not by an interval-based leading-degree test. Their true
leading coefficients and the center leading coefficient all separate.
The signed Bernstein real covers give \(4+2+2\) boxes; in each one the
two possible old penultimate choices fail the coefficient equality
by more than \(5\). This excludes the singular case under the stated
guards, not only a regular subdivision of those boxes.

### Regular old penultimate: two quadratic equations in the second clock

For this paragraph additionally require a nonzero primitive scale
\(\gamma\), \(V_T(d)\ne0\), and
\([X^2]B_P\ne0\), with \(P\) as in (3). Use the affine quadratic \(K\),
affine \(C\), and \(f=(J-I)K\), so \(f+CK=\gamma Q\). For any model \(F\),
set \(U_F=(KF_F-F)/Q\) and \(B_F=CU_F/\gamma-F_F\).
The actual first row gives \(C(y)V_y=\gamma Q(y)\), hence
\(C(y),V_y\ne0\), and \(u_y=-f(y)/C(y)\).
Since (2) vanishes at \(y\), it gives \(B_P(y)=0\). This is quadratic
in the first clock with its leading coefficient guarded.

Put \(U=\mathcal M(Q(X-y)(X-z))=D_w\) and
\(W=\mathcal M(XQ(X-y)(X-z))=Uw\).
For \(m_j=A_{j+1}-z A_j\), set
\[
 \begin{aligned}
 A&\coloneqq m_1^2-m_0m_2,\quad B\coloneqq m_1m_2-m_0m_3,\quad
 G\coloneqq m_2^2-m_1m_3,\\
 \Omega(z)&=G-TB+T^2A,\qquad N\coloneqq B-(T+y)A.
 \end{aligned}
 \tag{5}
\]
Thus \(UD_y=\Omega(z)\) and \(U(D_T-D_y)=(T-y)N\).
Insert the actual mask scale \(\lambda=kD_T\) into the first
calibration and divide the true non-old factor \(y-T\). This gives
\[
 \mathscr M(y,z)\coloneqq
 [\gamma Q_T(y)-C(y)K[y,T]]\Omega(z)-kC(y)N=0,
 \tag{6}
\]
where \(K[y,T]\) is the polynomial divided difference.
This is quadratic in \(z\). It is not the zero polynomial at an
eligible \(a,y\): the coefficient matrix of \(A,B,G\) as polynomials
in \(z\) has determinant \(-\det(\mathsf H_T)^2\).
Indeed \((-G,B,-A)^\mathsf T=\operatorname{adj}(\mathsf H_T)
(1,z,z^2)^\mathsf T\) by taking the cross-product of the rows of
\(\left[\begin{smallmatrix}-z&1&0\\0&-z&1\end{smallmatrix}\right]\mathsf H_T\).
A zero coefficient of \(G\) in (6) would then leave the nonzero
coefficient \(-kC(y)\) of \(B\). Thus after fixing \(a,y\) there are at
most two \(z\)'s. The final non-old label is uniquely \(w=W/U\), with
\(U=D_w\ne0\).

The independent paid comparison is the genuine shared second-right
quadratic, not another evaluation of \(P\). Write
\(\delta=((S-I)\mathbf V)_z\), \(\nu=z-y-2\), and use the actual
old-null commutator, with values \(-V_y\) and \(-V_z+\nu\delta\)
at the first and second rows. At the second row, multiplying the
first strict coefficient by \(V_y\) gives \(\delta\).
For a zero-initial-mean model \(F\), compare its corrected pure mean
at \(y,z\). The resulting row annihilates
\(((z-y)V_z,\delta)\):
\[
 r_F\coloneqq\bigl(B_F[z,y],\,U_F(z)/\gamma+\nu B_F(y)\bigr).
 \tag{7}
\]
Indeed the corrected value at a site is the actual mean plus
\(B_F(x)V_x+(U_F(x)/\gamma)((S-I)\mathbf V)_x\).
At \(y\) this fixes its multiple of the commutator. The actual
primitive of \(X\mathbf V\) has model \(J(XK)\), mean \(yV_y\)
at \(y\), and \(zV_z+y\delta\) at \(z\).
Thus its row is
\[
 r_X\coloneqq \bigl(p_X[z,y],\,
               y+U_{J(XK)}(z)/\gamma+\nu p_X(y)\bigr),
 \qquad p_X=X+B_{J(XK)} .
 \tag{8}
\]
Both rows in the determinant
\(\mathscr R(y,z)=\det(r_X,r_{R_T})\) annihilate the same nonzero
vector (its second component is nonzero in the linked chart).
Each entry is at most affine in \(z\); \(\mathscr R\) is quadratic.
No division by a row entry is used, so an identically zero
\(r_X\) at an individual clock pair is not discarded.

Two tempting extra rows are redundant. First, after (2), (6) and
\(B_P(y)=0\), the predicted penultimate mean already vanishes at
\(T,d,y\). Its first three moments at \(\{\tau,z,w\}\) are those of
the scaled \(\tau\) unit: the correction \(uF_P\) has zero first
three moments, by the reciprocal hull-derivative identities.
The three-site Vandermonde forces the other two remaining means
to vanish. In particular a second \(P\)-evaluation cannot replace
\(\mathscr R\). Second, integration by parts gives
\(J(XK)+(J-I)^2K=(X-2)JK+K\); its interpolant is
\((X-2)(1-C)+1\), its quotient divided by \(\gamma\) is \(2-X\),
and its model correction is \(1-X\). The row of \((S-I)^2\mathbf V\)
therefore cancels (8) identically. It yields no affine linear
clock relation.

### Why the six regular projections are genuinely finite

Fix the exact head constants and take their real coefficient field
\(\mathbb K=\mathbb Q(\mathcal M(1),\ldots,\mathcal M(X^6))\).
All model coefficients are over this field by the invertible
five-row moment matrix. For each of the six ordered old roles
\((T,\tau,d)\) take the padded quadratic/quadratic resultant in \(z\)
of \(\mathscr M,\mathscr R\), and then the determinant of multiplication
by this resultant in \(\mathbb K(a)[y]/(B_P(y))\), using the monic
quadratic. This is one rational function of \(a\) for each role.
The first determinant can use \(w_{20}^2-w_{21}w_{10}\), with
\(w_{ij}=m_i r_j-m_j r_i\) for the two ascending coefficient arrays.
At an actual common first clock \(y\), evaluation makes the
multiplication operator non-surjective, so the rational function must
vanish. The same necessity holds at a degree drop of either \(z\)
polynomial, because their padded Sylvester matrix still has the
common-root evaluation in its kernel.

All rational-function denominators used in this construction are
guarded: the genuine old-family denominators, the old clock differences
and \(K(i)\) in interpolation, \(\gamma\), and the leading coefficient
of \(B_P\) in forming the quotient. The \(V_T(d)\) guard ensures a
nonzero penultimate model in (3); \(\det(\mathsf H_T)\ne0\) is the separate
guard making (6) a genuine nonzero polynomial in each eligible second
clock fibre. At the exact test parameter \(a=0\), all six rational functions
separate from zero by more than \(2^{23}\), with these guards checked.
The replay encloses exactly the designated sealed head, so the sampled
nonzero values establish nonidentity over the stated field, not for a
fitted approximation. Each nonzero rational function has finitely many
eligible real zeros. There are at most two eligible \(y\)'s and at most
two \(z\)'s for each, and \(w\) is fixed as above. This is a clock-only
finiteness result.

### The old-penultimate model guards are automatic

Keep the regular real affine sole-terminal-mask chart of the
preceding old-penultimate argument. In particular the terminal
\(T\) and its unmasked penultimate \(\tau\) are distinct old
labels, the two initial labels are non-old, and retain the
physical and old-family guards above. Write \(d\) for the
remaining old label. Then \(V_T(d)\ne0\) and
\([X^2]B_P\ne0\) for the homogeneous model \(P\) in (3).
Thus no separate condition on either model coefficient is
needed in the preceding finite-clock result. The already
excluded singular Hankel and zero second-tap cases are not
reintroduced; no regular nonzero-coefficient frame is excluded
by this supplement.

For the first coefficient, if \(V_T(d)=0\), the actual
penultimate model \(R_\tau+\eta V_T\) still vanishes at \(d\)
by (2), so \(R_\tau(d)=0\). Both are polynomials in the old
parameter. In the ordered roles
\((T,\tau)=(1,a),(1,b),(a,1),(a,b),(b,1),(b,a)\), the complete
real covers of \(V_T(d)\) give \(4,4,5,1,5,1\) boxes.
The opposite evaluation \(R_\tau(d)\) separates by more than
\(2^{-6}\) in every box. No old-model denominator is used to
exclude these possibilities.

For the other coefficient, keep the old numerators
\(K_n=2DK,\ C_n=3S_2DC,\ F_s=(a-1)^2S_2E_b\) and
\(H_0=(a-3)(a-2)^2(a-1)^3\) from the shared interpolation.
The coefficient of \(X^2\) in \(I_n=F_sF_P\) is
\(S_2E_bP(1)+2E_bP(a)-DP(b)\).
With \(U_n=(K_n I_n-2DF_sP)/Q\) the model numerator is
\(C_nU_n-2H_0 I_n=2H_0F_sB_P\). Its leading coefficient uses only
\([X]U_n=[X^2]K_n[X^2]I_n-2DF_s[X^4]P\).
The degree-three coefficient of
\(3S_2D(J-I)K_n+C_nK_n=2H_0Q\) gives the exact scale
\[
 \frac{H_0E_b}{D}[X^2]B_P
       =\sum_{j=0}^4 v_j(a)[X^j]P,\qquad
 2(a-1)^2 v_j
       =-[X^2]K_n(S_2E_b+2E_ba^j-Db^j)
        -2(a-1)^2E_b[X]C_n\,{\bf1}_{j=4}.                  \tag{21}
\]
The \(v_j\) are integer polynomials of degree six. Modulo
\(E_b\) they are \(v_0 b^j\): the displayed expression gives
this after cancelling the unit \(2(a-1)^2\).
So when \(d=b\), the right-hand side of (21) divides
exactly by \(E_b\), since \(P(b)=0\). This guard factor,
already excluded in the regular family, is not an exceptional
clock root to be restored. No other factor is removed.

The resulting six leading-coefficient polynomials have
degrees \(9,12,8,9,11,9\), with signed real covers of
\(5,8,4,5,7,5\) boxes. All required old denominators separate.
At these exact parameters \(B_P(y)=0\) is affine since
\([X^2]B_P=0\), and \([X]B_P\) separates by more than \(2^5\),
so the only possible first clock is \(-B_P(0)/[X]B_P\).
Use the same scalar mask quadratic (6) to lift the second
clock. In an actual frame it also vanishes at the remaining
non-old label \(w\), since the scalar calculation of (5)–(6)
is unchanged by interchanging \(z,w\). In particular a genuine
quadratic with two distinct real roots is needed. The replay
separates its leading coefficient and discriminant on each
lift; two discriminants are negative. Its exact directed
quadratic formulas give \(10,14,8,10,12,10\) real second-clock
lifts. Every one fails the same genuine paid compatibility
\(\det(r_X,r_{R_T})=0\) by more than \(1/2\).
There is no extra primitive condition and no new nested norm.

Run `sdirk16-affine-masked-terminal-hankel.py --old-penultimate-guards`
beside the shared sealed provider. The default replay is unchanged;
both modes share the numerical scalar quadratic. The common
old-parameter and finite-fibre projection above is therefore
valid throughout this regular sole-terminal-mask old-penultimate
chart. This is finiteness of clocks only, not finiteness of taps,
an exclusion of regular frames, or an unrestricted stage bound.

### The old penultimate gives a nonzero common clock cubic

Continue the same regular affine chart with the sole mask at an
old terminal \(T\), an old unmasked penultimate \(\tau\), and the
remaining old label \(d\). The polynomial \(P\) is the actual
homogeneous penultimate model (3). We first show \(P(T)\ne0\).
This ensures that a single model identity recovers the hull of
the three non-old clocks \(y,z,w\), whichever of \(d,w\) is third.

#### The terminal evaluation cannot vanish

The necessary old-parameter equation for a zero terminal evaluation is
\[
 \frac{P(T)}{T-d}
   =\sum_{0\le k<j\le4}
       \bigl([X^k]V_T[X^j]R_\tau-[X^k]R_\tau[X^j]V_T\bigr)
       (Td)^k\sum_{\ell=0}^{j-k-1}T^{j-k-1-\ell}d^\ell=0.       \tag{22}
\]
The division is the exact alternating monomial identity, not a
leading-degree trim. The denominator \(T-d\) is nonzero in an
actual frame. In the ordered roles \( (1,a),(1,b),(a,1),(a,b),(b,1),(b,a)\),
the cleared degrees are \(5,5,7,6,7,6\), with
\(3+3+5+4+5+4\) ordinary old boxes; all regular old scales separate.
The same quadratic \(B_P(y)=0\) gives 44 first-clock boxes
(two negative discriminants), and the same (6) gives 84 second-clock
boxes (two further negative discriminants). The leading coefficients
and all discriminants separate before using directed quadratic
formulas. Every lift fails the existing paid compatibility
\(\det(r_X,r_{R_T})=0\) by more than \(2^{-4}\).
Thus \(P(T)\ne0\) on the original regular chart. Run
`sdirk16-affine-masked-terminal-hankel.py --old-penultimate-cubic-pivot`
beside the same sealed provider. This uses the same lift loop as
the model-guard replay; it is not a new nested projection.

#### A Hankel identity gives the genuine cubic

Let \(h(X)\coloneqq(X-y)(X-z)(X-w)\) be the actual non-old hull,
let \(D_\Pi\coloneqq D_yD_zD_w\), and use the quadratic
\(\Omega_Q\) from the three non-old \(Q\)-moments:
\[
 q_j\coloneqq\mathcal M(QX^j),\qquad
 \Omega_Q(x)\coloneqq(q_2-xq_1)^2-(q_1-xq_0)(q_3-xq_2),
 \qquad \sigma\coloneqq\lambda/D_\Pi .
\]
Here \(\Omega_Q(x)=D_vD_s\) at each non-old \(x\), with
\(\{v,s\}=\{y,z,w\}\setminus\{x\}\).
This is the three-site cardinal polynomial, not the different
four-site cofactor expression \(\Omega(z)\) in (5).

For the four-site Hankel matrix \(\mathsf H_T\) of (1),
Cauchy–Binet gives the useful identity
\[
              h(T)\det\mathsf H_T=D_\Pi-D_T\Omega_Q(T).          \tag{23}
\]
Indeed, write \(\nu_x=q_xQ(x)\) on the non-old sites, where
\(q_x\) denotes the pooled weight, and write
\(\omega_T=q_TQ_T(T)\). The all-non-old minor is \(D_\Pi/h(T)\):
each of its three weights is \(\nu_x/(x-T)\), and the
three derivative products of \(h\) have the negative of the
squared Vandermonde sign. The other three signed-weight minors
sum to
\(\omega_T\sum_{i<j}\nu_i\nu_j(i-T)(j-T)(i-j)^2
=-\omega_T\Omega_Q(T)\).
Finally \(\omega_T h(T)=D_T\). No sign condition on the weights
is used.

Both \(P\) and its old interpolant \(F_P\) vanish at \(d\).
Put
\[
 A\coloneqq P/(X-d),\quad L\coloneqq F_P/(X-d),\quad
 \mathfrak h(X)\coloneqq C(y)\Omega_Q(y)A(X)+f(y)\Omega_Q(X)L(X).
                                                               \tag{24}
\]
The true first calibration gives
\(\sigma=-f(y)/(C(y)\Omega_Q(y))\).
By (2), at every non-old site \(x\) the actual zero
penultimate mean gives \(A(x)=u_x L(x)=\sigma\Omega_Q(x)L(x)\).
Hence \(\mathfrak h\) vanishes at all three and has degree at
most three. At \(T\), \(L(T)=A(T)/k\) and \(\lambda=kD_T\), so
(23) gives
\[
 \mathfrak h(T)=\frac{C(y)\Omega_Q(y) A(T)\det\mathsf H_T}{D_\Pi}\,h(T)
     \ne0,\qquad
 \lambda[X^3]\mathfrak h=-f(y)A(T)\det\mathsf H_T.                \tag{25}
\]
Every factor asserted nonzero is actual: the clocks are
distinct, the shares are nonzero, the first calibration separates
\(C(y)\), (22) excludes \(A(T)=0\), and the singular Hankel
case is excluded above. Thus \(\mathfrak h\) is a nonzero
multiple of the exact hull. The remaining pair obeys the
quadratic obtained by exact division by \(X-y\). Equivalently
use \(C(y)\Omega_Q(y)A[X,y]+f(y)(\Omega_Q L)[X,y]\), where
brackets denote polynomial divided differences. It depends only
on \(a,y\), and the formula does not divide by a near collision.

#### An actual third-row comparison at the non-old clock

This hull also eliminates the missing non-old clock from an
actual third-row comparison. Use the two old-null inputs of
(16), with \(F_1=(X-y)K,\ F_2=f\), and let
\(H_j=(S-I)\mathcal E(F_j)\).
Each \(H_j\) has model \(\mu F_j\) through length four and zero
first two means. With \(P_d=Q/(X-d)\), the paid row \(qP_d\)
leaves just the two possible contributions from \(d,w\).
Write \(\beta=B_{R_T}(y)\ne0\), which follows from the actual
nonzero corrected terminal entry at the mask. Define
\[
 \Xi_d\coloneqq
 \frac{\mathcal M(P_d\mathfrak h)+
              f(y)A(T)\det\mathsf H_T/K(d)}{\mathfrak h(d)},\qquad
 m_j\coloneqq\mathcal M(P_d\mu F_j).
                                                               \tag{26}
\]
The denominator is nonzero because \(\mathfrak h\) has exactly
the three non-old roots. In fact
\(\Xi_d=(D_d-\lambda/K(d))/h(d)
=q_d P_d(d)(1-u_d/K(d))\) by (25).
The corrected primitive at old \(d\) gives
\(\beta(H_1(d),H_2(d))=(1-u_d/K(d))(A_d,B_d)\) with the
same receipts as (16), regardless of the middle order.
Therefore, when the actual third clock is \(w\), the two paid rows give
\[
 \beta(m_1,m_2)-\Xi_d(A_d,B_d)
   =\beta q_wP_d(w)S_{wz}\,((z-y)V_z,\delta).
                                                               \tag{27}
\]
The left side depends only on \(a,y\). The comparison needs
neither the zero-mask endpoint pivot nor division by \(V_z\)
or by \(S_{wz}\). When that last tap is zero the vector is
zero; when nonzero it supplies the actual direction in the two
shared early rows. No general exclusion of the nonzero-tap
regular frames is asserted.

### The third-row tap is nonzero and the second clock is a rational graph

Keep the same regular real affine sole-terminal-mask chart with
old unmasked penultimate. If the third live clock is the remaining
old label \(d\), the earlier adjacent-pair argument for (16)
already proves \(S_{dz}\ne0\). If it is the other non-old label
\(w\), the terminal-one wedge extends to the sole terminal mask
as in the [shared terminal-one proof](SDIRK16-OLD-TERMINAL-OFF-MASK.md#a-non-old-third-clock-cannot-have-zero-tap).
Here we cover the four remaining side terminal roles. This also
gives a rational second clock under each of the six ordered
old roles and either middle order. It does not exclude regular
frames with a nonzero tap.

#### A pair of paid terminal equations excludes a zero tap

Suppose \(S_{wz}=0\). For the actual inputs of (16), \(H_j\)
of length at most four is then supported only on the three old
labels. Hence the paid moment
\(\mathcal M(Q_T\mu F_j)\) equals \(q_T Q_T(T) H_j(T)\).
With \(T\) masked the literal term
\(\mathcal E(\mu F_j)_T\) is zero. Moreover
\(Z_T=-1/(\beta q_T)\). Since the corrections to the two
primitives are \(-p_X(y)Z\) and \(-(1-p_X(y))Z\), one gets the
two direct terminal equalities
\[
 \beta \mathcal M(Q_T\mu F_1)=Q_T(T)p_X(y),\qquad
 \beta \mathcal M(Q_T\mu F_2)=Q_T(T)(1-p_X(y)).                 \tag{28}
\]
These use only the existing paid moments and the actual mask.
There is no division by a primitive response.

For each monomial terminal model, the three coefficients of
\(B_n=C_nU_n-2H_0 I_n\) divide exactly by
\(D S_2(a-1)^2\). Define the normalized model
\(\widetilde B_R\coloneqq B_n/(D S_2(a-1)^2)=2H_0E_bB_R/D\).
Each monomial coefficient has old degree at most six.
With \(p_n=4E_bp_X\) and \(F_j^n=2DF_j\), the two equations (28)
become
\[
 Z_1\coloneqq\widetilde B_R(y)\mathcal M(Q_T\mu F_1^n)
                        -H_0Q_T(T)p_n(y)=0,\qquad
 Z_2\coloneqq\widetilde B_R(y)\mathcal M(Q_T\mu F_2^n)
                        -H_0Q_T(T)(4E_b-p_n(y))=0.             \tag{29}
\]
Here \(Z_1,Z_2\) have respective \(y\)-degrees at most three and
two and old degree at most twelve. There is one padded
quadratic/quadratic projection of \(\widetilde B_P(y)\) and
\(Z_2\) for each role. When \(d=b\), every coefficient of
\(\widetilde B_P\) contains \(E_b\): modulo this guard
\(\widetilde B_{X^j}=b^j\widetilde B_1\) coefficientwise and \(P(b)=0\).
Divide that exact factor before forming the projection.

For both polynomials the constant term at \(y=4-a\) is
divisible by \(H_0\), verified in the formal coefficient ring.
In the translated padded Sylvester determinant the last column
is made of such constant terms, giving the exact factor
\(H_0=(a-1)^3(a-2)^2(a-3)\). The translation has determinant
one; none of these old poles is allowed in the regular chart.
Thus in the order \((T,\tau)=(a,1),(a,b),(b,1),(b,a)\)
the raw projection degrees are \(40,42,46,42\) and the reduced
degrees are \(34,36,40,36\), with the leading degrees separated.
The full real covers have \(22+22+28+20\) old boxes and
\(44+44+56+40\) first-clock boxes. Every first-clock lift fails
\(Z_2=0\) or \(Z_1=0\) by more than \(2^{-13}\).
There are no second-clock lifts or new model banks.

#### Both middle orders now have the same rational projection

At an old third clock use the actual nonzero receipt pair
\((A_d,B_d)\) of (16); at a non-old third clock use the
left side of (27). The established nonzero tap makes either
pair a nonzero multiple of the actual \(((z-y)V_z,\delta)\).
Both affine early rows \(r_X,r_{R_T}\) annihilate that pair.
Write the comparisons in \(\nu=z-y-2\) as \(c_X+s_X\nu\)
and \(c_R+s_R\nu\). If both slopes were zero, both comparisons
would vanish identically. The algebraic argument (18)–(20)
up to the shared fitted \((T,a,y)\) boxes needs only a nonzero
fixed annihilated direction, not an old third clock.
On its \(0+6,\ 2+10,\ 2+10\) boxes, both actual old penultimate
choices now fail \(B_P(y)=0\): all 60 evaluations separate
by more than \(1/4\).
It follows that \(s_X^2+s_R^2>0\) at a genuine frame, so
\[
       z=y+2-\frac{s_Xc_X+s_Rc_R}{s_X^2+s_R^2}.                \tag{30}
\]
This recovers \(z\) rationally from \(a,y\) in each middle
order, with \(w\) fixed by scalar precision. The argument does
not solve the remaining regular \(a,y\) equations or assert
realization of a projected frame.

Run `sdirk16-affine-masked-terminal-hankel.py --old-penultimate-third-graph`
for the four side zero-tap projections and the shared slope
boxes. The terminal-one zero-tap replay is unchanged.

### The regular terminal-one sole-mask role with penultimate \(a\)

Keep the preceding regular affine sole-terminal-mask hypotheses,
with \(T=1,\ \tau=a,\ d=b\) and \(b=2a-1\). Both starts are non-old.
The regular old scales
\(D,S_2,E_b,H_0,3a-5\) are nonzero, and the feed, protected
isolation, weighted adjoint, nonzero shares, distinctness,
nonzero grouped mean and absence of a length-three pure mean
kernel are as above. Use the already proved penultimate model
guards \(V_1(b)\ne0\), \([X^2]B_P\ne0\), and nonsingular
\(\mathsf H_T\), together with the regular primitive scale \(\gamma\ne0\).
The argument uses only the actual terminal and early scalar and paid
equations; it does not
assume which of \(b,w\) is the third live clock. The goal is to exclude
the role by a single projected real parameter and the actual
first- and second-clock conditions.

#### Two homogeneous eliminations

Let \(Q_1=Q/(X-1)\), and use the earlier model
\(P=V_1(b)R_a-R_a(b)V_1\). Keep \(K_n=2DK,\ C_n=3S_2DC\),
\(c_s=3S_2D,\ e=E_b\), and \(H_0=(a-3)(a-2)^2(a-1)^3\).
In the scalar mask equation and the early compatibility \(\mathscr R\)
of (6)–(8), use the polynomial scales
\[
 \begin{aligned}
 F&\coloneqq (2H_0/D)B_P,\\
 L&\coloneqq \rho_n(y)\Omega_T(z)+C_n(y)N(y,z),\\
 R&\coloneqq(8H_0e/D)\det(r_X,r_{R_1}),\\
 \rho_n(X)&\coloneqq
 \frac{C_n(X)K_n[X,1]-2H_0Q_1(X)}{D}.
 \end{aligned}                                                   \tag{31}
\]
Here \(\Omega_T,N\) are the four-site scalar cofactors (5).
The scale for \(L\) relative to (6) is \(-c_s/K(1)\).
These are polynomial identities: in the model bank first
use \(\widetilde B_R=B_n/(DS_2(a-1)^2)\) and
\(\widetilde U_R=3U_n/(a-1)^2\).
The exact \(e\) quotient in \(F=\widetilde B_P/e\) uses \(P(b)=0\).
The raw compatibility determinant in the \(4e\)-scaled \(X\) row
and the \((2H_0e/D)\)-scaled terminal row also has an exact coefficient
factor \(e\), checked on the five monomial terminal models before
enclosing the sealed head. Dividing it gives \(R\) in (31).
All scales are nonzero in the actual chart.

Both \(L,R\) have bidegree at most \((2,2)\) in \((y,z)\).
Writing their ascending \(z\)-coefficients as \(l_i,r_i\), set
\(w_{ij}\coloneqq l_i r_j-l_j r_i\).
The padded quadratic/quadratic resultant
\[
                  \mathscr E\coloneqq w_{20}^2-w_{21}w_{10}        \tag{32}
\]
must vanish at the actual \(a,y\); the evaluation kernel at the
true \(z\) requires no leading-degree assumption on the terminal
comparison. The outer padded resultant is \(\operatorname{Res}_y(F,\mathscr E)\).
Here \(F\) has old degree at most nine and \(y\)-degree two.
One may compute the latter resultant without monic division:
if \(\mathscr E=\sum g_i y^i\) padded to \(n=8\), put
\(S_0=2,\ S_1=-F_1,\ S_i=-F_1S_{i-1}-F_0F_2S_{i-2}\).
The coefficient formula is
\[
 \operatorname{Res}_y(F,\mathscr E)=
 \sum_i g_i^2 F_0^i F_2^{n-i}
   +\sum_{i<j}g_i g_j F_0^i F_2^{n-j}S_{j-i}.
\]
It follows from \(F_2^n\mathscr E(y_1)\mathscr E(y_2)\) in the fraction field
and is a polynomial identity, including specialized degree drops.
The degree-132 coefficient of this projection separates.

#### Exact local factors and restored old fibres

**Local factor lemma.** In a commutative ring \(A\), let \(\mathfrak a\)
be an ideal and \(W\in A[Y]\) monic of degree \(s\ge1\).
If \(F\in(\mathfrak a,W)^m\), \(G\in(\mathfrak a,W)^n\), and their
Sylvester degrees are padded to \(p\ge sm,\ q\ge sn\), then the
determinant belongs to \(\mathfrak a^{smn}\).
The leading coefficients of \(F,G\) need not be units.

Indeed, the polynomials \(Y^rW^j\) with \(0\le r<s\) are
monic of degree \(sj+r\), giving a unipotent change of basis in
each degree range. A coefficient at \(Y^rW^j\) of any
polynomial in \((\mathfrak a,W)^h\) belongs to
\(\mathfrak a^{\max(h-j,0)}\), since multiplying by \(W^i\)
shifts the second index by \(i\).
Use this basis in the input blocks and output of the Sylvester map.
Assign height \(m+i\) to the row \(Y^rW^iF\) and height \(n+j\)
to the row \(Y^rW^jG\). For each \(1\le \ell\le m+n\), the
first \(s\ell\) columns use distinct rows in a determinant term.
At most \(s\max(\ell-m,0)+s\max(\ell-n,0)\) rows have height
below \(\ell\). Every other chosen entry contributes an ideal
power at level \(\ell\), since its column level is below
\(\ell\) and its row height is at least \(\ell\). Each entry
pays for all such levels by its coefficient bound.
Summing the lower bound on the number of contributions over
\(\ell\) gives \(smn\), proving the lemma.

At the old poles \(a=1,2,3\) use \(Y=y+a-4\).
The identity \(C_n(4-a)=H_0\) and the exact bank calculation give
\(F\in(H_0,Y)\) and all coefficients in \(z\) of \(L,R\) in
\((H_0,Y)\). Thus the four rows of the inner Sylvester determinant
give \(\mathscr E\in(H_0,Y)^4\). Use the lemma with \(W=Y\) to
get \(H_0^4\) in the outer resultant.

For \(G_b=2a^3-14a^2+23a-9\) use \(Y=y-b\).
Now \(F\in(G_b,Y)\) and every coefficient in \(z\) of \(L\)
lies in \((G_b,Y)\); no such assertion is required for \(R\).
The two scalar rows give \(\mathscr E\in(G_b,Y)^2\).
The lemma gives \(G_b^2\) in the outer resultant.
These constant evaluations are exact before enclosing the head:
the first model's coefficient division by \(E_b\) retains the
memberships since \(E_b\) is coprime to \(H_0G_b\).
The factors \(H_0,G_b\) are coprime, so the two removals leave degree
\(102\).

The old poles are forbidden, but \(G_b=0\) is not: it is the
exact \(C(b)=0\) family. At those parameters alone the first
polynomial has factor \(y-b\), and a genuine first clock is
non-old. Restore all its real parameter roots using
\(F/(y-b)\) there. Every ordinary parameter box uses the
undivided \(F\). The reduced degree-102 polynomial and the restored cubic give
54 ordinary and three restored boxes. The three cubic roots
are distinct, by the sign changes on \((0,1),(1,2),(3,5)\).
The exact degree-at-most-two remainder of the reduced projection
modulo \(G_b\) separates on all three restored boxes.
Their fibre division is by the exact forbidden \(y-b\) only,
not by a near collision in an ordinary box.

#### Test the actual early rows

The three-site cardinal identity gives \(\Omega_Q(y)=D_zD_w\ne0\).
Define the pair using the first calibration and
\(f=(J-I)K\):
\[
 \begin{aligned}
 s_y&\coloneqq C(y)\Omega_Q(y),\\
 N_0&\coloneqq s_y K(z)+f(y)\Omega_Q(z),\\
 D_0&\coloneqq\frac{s_y f(z)-f(y)C(z)\Omega_Q(z)}{z-y}.
 \end{aligned}                                                   \tag{33}
\]
The numerator of \(D_0\) vanishes at \(z=y\) identically.
Since \(u_z=-f(y)\Omega_Q(z)/s_y\), the actual vector
\(((z-y)V_z,\delta)\) equals \((z-y)(N_0,D_0)/s_y\).
It is nonzero even if the second strict coefficient vanishes:
\(\delta+C(z)V_z=\gamma Q(z)\ne0\).
Thus the lifts must satisfy both \(r_{R_1}\cdot(N_0,D_0)=0\)
and \(r_X\cdot(N_0,D_0)=0\), not just their compatibility.
The scalar quadratic (6) is not the zero polynomial by the
Hankel guard. Both \(z\) and \(w\) are roots by symmetry of its
scalar moment derivation, so its leading coefficient is nonzero
in a genuine frame.
On the directed lifts the leading coefficients separate.
Both real roots of each lifted quadratic are covered by the
outward formula. For a discriminant enclosure \([l,h]\) in
fixed-point units \(2^{-q}\), if \(h<0\) there is no real root;
otherwise the integer square roots of
\(2^q\max(0,l)\) and \(2^q\max(0,h)\), rounded down and up
respectively, enclose every needed radical. When the two root
boxes overlap the replay takes their union hull. The same
procedure is used for the first-clock quadratic; at a restored
fibre the exact quotient is linear. Direct interval Newton
intersections preserve all roots, not only simple ones.

There are 111 first-clock boxes; in 20 of them the inner
resultant separates. The remaining 91 give 176 second-clock
boxes. Each separates one of the two actual cardinal comparisons
or the early compatibility by more than \(2^{-10}\); the
20 inner cuts have the same strict lower bound. No extra
assumption on \(V_z\) or the non-old third gain is used.
This excludes precisely the specified regular sole-mask role,
in both middle orders. It does not address zero masks, another
terminal or penultimate, or unrestricted width.

Run `sdirk16-affine-masked-terminal-hankel.py --old-penultimate-early-one-a`.
This opt-in mode reuses the existing affine model and directed
cover with one deep certified enclosure of the same head.
It checks positive, negative, zero and sign-straddling quadratic
discriminants, and checks the exact factor on all three restored
linear lifts. There is no standalone head data or saved numerical
root list. Other replay modes retain their original precision
and checks.

### The other regular terminal-one sole-mask role, with penultimate \(b\)

Keep the same physical, real affine and model nonvanishing hypotheses
as in the preceding terminal-one proof, now with \(\tau=b,\ d=a\).
Use \(P=V_1(a)R_b-R_b(a)V_1\) from (3). The early polynomials \(L,R\)
from (31) and their inner determinant (32) are unchanged. The first
clock instead satisfies \(F=\widetilde B_P=0\), without division by
\(E_b\). Its old degree is at most 12 rather than nine. Thus the same
padded outer computation has degree at most 156, and the degree-156
coefficient separates.

#### The extra double factor at \(a=2\)

The preceding local factor lemma still gives \(H_0^4\).
It also gives a square from the restored \(C(a)=0\) family. Write
\[
             G_a\coloneqq a^5-14a^4+60a^3-90a^2+45a-6 .
                                                              \tag{34}
\]
The identity \(C_n(a)=-(a-2)G_a\), together with \(P(a)=0\) and
\(Q_1(a)=0\), gives \(F\in(G_a,y-a)\) and every \(z\)-coefficient
of \(L\) in \((G_a,y-a)\). Indeed \(I_n(a)=0\) in the normalized
interpolation. The two scalar rows give
\(\mathscr E\in(G_a,y-a)^2\); apply the lemma with \(m=1,n=2\)
to obtain \(G_a^2\). No condition on \(R\) at \(y=a\) is used.

At \(t=a-2\) we can improve the eighth power supplied by \(H_0^4\).
In the local coefficient ring centre the first clock at the exact
zero of \(C_n\); put
\[
       y_*\coloneqq -[X^0]C_n/[X]C_n,\qquad Y\coloneqq y-y_* .
                                                              \tag{35}
\]
The slope is \(-6\) at \(a=2\), hence a unit in this ring.
By \(C_n(4-a)=H_0\), the new centre differs from \(4-a\) by a
multiple of \(t^2\). Also \(y_*=a\bmod t\).
Since \(I_n(a)=Q_1(a)=0\), the constant terms at \(Y=0\) of \(F\)
and of every \(z\)-coefficient of \(L\) gain one factor of \(t\):
their terms with \(C_n(y_*)\) vanish, and the remaining terms
contain \(H_0 I_n(y_*)\) or \(H_0 Q_1(y_*)\). Consequently
\(F\in(t^3,Y)\) and the two scalar rows are in \((t^3,Y)\).
The two compatibility rows remain in \((t^2,Y)\) by the old
centre shift. Thus
\[
                  \mathscr E\in(t^3,Y)^2(t^2,Y)^2 .
\]
Its coefficient orders in ascending \(Y\) start with \(10,7,4,2\),
and the first polynomial has constant coefficient of order at
least three. Entry by entry, these bounds are the sum of the
local Sylvester lemma's \((m,n)=(1,4)\) bounds with weight two
and its \((m,n)=(1,2)\) bounds with weight one. Each determinant
term pays both counts, giving \(t^{2\cdot4+2}=t^{10}\).
No leading coefficient of a first-clock polynomial is inverted.
The replay checks these constant evaluations after clearing only
powers of the slope in (35).

The exact removals are therefore
\((a-1)^{12}(a-2)^{10}(a-3)^4G_a^2\), leaving degree 120.
The three linear poles are forbidden; \(G_a=0\) is not.
The sign changes in
\((0,1/2),(1/2,1),(1,2),(4,5),(7,8)\) give all five real roots
of \(G_a\), and the polynomial is coprime to the old guards.
The reduced projection's degree-at-most-four remainder modulo
\(G_a\) separates on them. Restore each exact fibre using
\(F/(y-a)\), since an actual first clock is non-old. No
near-collision box is removed by this division.

#### The same directed lifts cut this role

The full real cover has 66 ordinary and five restored old boxes.
There are 137 first-clock boxes. The inner determinant cuts 28,
and the other 109 give 206 second-clock boxes by the same outward
quadratic lift. Each fails an actual cardinal comparison in (33)
or the early compatibility. All cuts exceed \(2^{-9}\).
This excludes \(T=1,\tau=b\) in either middle order, with no
assumption on \(V_z\) or on a non-old third-row gain. Together
with the preceding section it excludes both old penultimate
choices in this same regular sole-mask terminal-one chart only.

Run \(\texttt{sdirk16-affine-masked-terminal-hankel.py --old-penultimate-early-one-b}\).
The two terminal-one modes share the same formal row bank, deep sealed
head, outer projection and directed lift; only the first model and
the proved factors/restores differ. The previous
\(\texttt{--old-penultimate-early-one-a}\) mode and the default and
other opt-in modes retain their original computations.

### Regular sole mask at \(a\) with old penultimate \(1\)

Keep the same regular real affine fixed-head sole-mask chart and the
physical and model nonvanishing hypotheses above, now with
\(T=a,\ \tau=1,\ d=b\). The two starts are non-old, and either \(b\)
or the third non-old clock can be next. The first model in (3) is
\(P=V_a(b)R_1-R_1(b)V_a\). It vanishes at \(b\), so the same exact
\(E_b\) division gives the first polynomial \(F=\widetilde B_P/E_b\)
and the necessary equation \(F(y)=0\).

Use the same scaled early equations (31), with the four-site cofactors
from \(Q_T=Q/(X-a)\) and the actual terminal row \(R_a\).
Here \(K_n(a)=-DS_2\), so the mask numerator is especially simple:
\[
        \rho_a(X)\coloneqq
        \frac{3f_n(X)-C_n(X)}{X-a},\qquad f_n=(J-I)K_n .
                                                              \tag{36}
\]
Indeed, subtract \(2H_0 Q_T\) from \(C_n K_n[X,a]\) and use
\(3S_2D f_n+C_nK_n=2H_0Q\); the difference divides by \(K_n(a)\)
to give (36). Its numerator vanishes at \(a\) identically.
Thus \(L=\rho_a(y)\Omega_T(z)+C_n(y)N(y,z)\) is \(6D\) times
the actual scalar equation (6). The compatibility is the same
\((8H_0 E_b/D)\det(r_X,r_{R_T})\) from (31), now with \(T=a\).
These are true nonzero scales in this chart.

The exact affine formulas give old-degree cap six for \(L\) and for
each monomial terminal model's compatibility numerator, both of
bidegree at most \((2,2)\) in \((y,z)\). The coefficients of \(R_a\)
have old degree at most two, so the compatibility numerator with
that model has old degree at most eight. Since \(V_a\) is affine in
\(a\) and \(R_1\) is fixed, the coefficients of \(P\) have old
degree at most five. The normalized monomial \(B\)-model has old
degree at most six, and dividing by \(E_b\) gives cap eight for
\(F\). Consequently the same inner determinant (32) has old cap 28
and first-clock cap eight. The padded outer resultant has old cap
\(2\cdot28+8\cdot8=120\), with separated degree-120 coefficient.

The same exact constant evaluations give the two local factors.
At \(Y=y+a-4\), \(C_n(4-a)=H_0\) and the normalized model bank
give \(F\in(H_0,Y)\). All the coefficients in \(z\) of \(L\) and
the compatibility lie in \((H_0,Y)\), since \(K_n(a)\) is a unit
at the old poles. The local factor lemma gives \(H_0^4\).
At \(Y=y-b\), \(P(b)=0,\ C_n(b)=-DG_b,\ Q_T(b)=0\) give
\(F\in(G_b,Y)\) and \(L\in(G_b,Y)\) coefficientwise in \(z\).
The two scalar rows of the inner determinant give its order two
there, hence \(G_b^2\) in the outer resultant. Both local checks
are exact before enclosing the head. Removing \(H_0^4G_b^2\)
leaves degree 90.

Restore all three real \(G_b=0\) parameters, using \(F/(y-b)\)
only on those exact fibres. The reduced projection's remainder
modulo \(G_b\) separates on each restored box. The full cover has
54 ordinary and three restored old boxes. The 111 first-clock
boxes give 19 inner cuts; the other 92 give 184 second-clock
boxes. Each fails one of the actual two early equations evaluated
on the cardinal pair (33), or their compatibility, by more than
\(2^{-15}\). No division by \(V_z\) or choice of the actual third
clock is needed. This excludes only the stated regular sole-mask
role, in both middle orders.

Run \(\texttt{sdirk16-affine-masked-terminal-hankel.py --old-penultimate-early-a-one}\).
The new opt-in uses the same formal interpolation bank, certified
head, outer projection and directed lifts. The two terminal-one
opt-ins and other modes are unchanged.

### Regular sole mask at \(a\) with old penultimate \(b\)

Keep the preceding regular real affine fixed-head hypothesis with
\(T=a,\ \tau=b,\ d=1\). The two starts are non-old; the actual
third is either \(1\) or the remaining non-old clock.
The first model is \(P=V_a(1)R_b-R_b(1)V_a\).
Use \(F=\widetilde B_P\), with no division by \(E_b\) in this
first polynomial. Its old-degree bound is nine: \(V_a\) is
affine and \(R_b\) is quadratic in the old parameter, and the
normalized monomial \(B\)-model has old cap six.
The side-\(a\) polynomials \(L,R\) are unchanged, including the
mask identity (36). Therefore the padded outer projection
has old degree at most \(2\cdot28+8\cdot9=128\);
its degree-128 coefficient separates.

#### The restored factor and the extra order at \(a=3\)

The remaining old label is now \(1\), so use
\[
                       G_1\coloneqq 4a^2-7a+1 .
                                                              \tag{37}
\]
In fact \(C_n(1)=(a-3)S_2G_1\), and \(P(1)=0\) gives
\(I_n(1)=0\). At \(Y=y-1\), the normalized first polynomial
belongs to \((G_1,Y)\). Since \(Q_T(1)=0\), all \(z\)-coefficients
of the scalar \(L\) belong to \((G_1,Y)\) as well. The two scalar
rows give \(\mathscr E\in(G_1,Y)^2\) and hence \(G_1^2\)
in the outer projection by the local factor lemma.
All these evaluations precede enclosure of the head, and
\(G_1\) is coprime to the old guards.

The common \(H_0^4\) factor still applies, but at \(t=a-3\)
recenter at \(y_*\) from (35). Here the slope of \(C_n\) is
\(-24\) at \(a=3\); both \(y_*-1\) and \(y_*-(4-a)\) are
multiples of \(t\). The terms containing \(C_n(y_*)\) vanish.
The other terms in the constant evaluations of \(F,L\) contain
\(H_0 I_n(y_*)\) and \(H_0 Q_T(y_*)\), respectively.
Both gain an extra \(t\), since \(I_n(1)=Q_T(1)=0\).
The constant \(z\)-coefficients of \(R\) still contain \(t\)
by the centre shift. With \(Y=y-y_*\),
\[
     F\in(t^2,Y), \qquad \mathscr E\in(t^2,Y)^2(t,Y)^2 .
\]
The coefficient powers of the second ideal start \(6,4,2,1\).
As in the termwise height count following (35), the bounds add
the \((1,4)\) and \((1,2)\) Sylvester counts, now both with weight
one. Their sum is six, so \((a-3)^6\) divides the outer
projection. The exact cleared substitutions check these
memberships without dividing by a first-clock leading coefficient.

The removals are exactly the proved
\((a-1)^{12}(a-2)^8(a-3)^6G_1^2\), leaving degree 98.
The three old poles are forbidden and the reduced values there
separate. \(G_1\) has two distinct real roots by the sign changes
in \((0,1)\) and \((1,2)\); restore both.
The reduced projection's linear remainder modulo \(G_1\) separates
on those two boxes. Use \(F/(y-1)\) only on these exact \(G_1=0\)
fibres, where an actual first clock is still non-old.

#### The actual early equations exclude both middle orders

The full real cover has 52 ordinary and two restored old boxes.
Of 106 first-clock boxes, 29 fail the inner determinant;
the other 77 give 154 second-clock boxes. Every such box fails
one of the two actual early equations on (33), now with terminal
model \(R_a\), or their compatibility. All 183 cuts exceed
\(2^{-15}\). No choice of the actual third clock and no division
by \(V_z\) enters these tests. This excludes both middle orders
in precisely the stated regular sole-mask \(T=a,\tau=b\) role.

Run \(\texttt{sdirk16-affine-masked-terminal-hankel.py --old-penultimate-early-a-b}\).
It shares the terminal-\(a\) mask and primitive rows, the sealed
head, and the same factor, cover and lift procedure. The previous
three opt-ins and the default and other modes are unchanged.

### Regular sole mask at \(b\) with old penultimate \(1\)

Keep the same regular real affine fixed-head sole-mask chart, now
\(T=b,\ \tau=1,\ d=a\). The two starts are non-old, and the third
is either \(a\) or the remaining non-old clock. Use the actual
first model \(P=V_b(a)R_1-R_1(a)V_b\) and \(F=\widetilde B_P\),
without an \(E_b\) division of this first polynomial.

#### The terminal-\(b\) row and its fourth power of \(E_b\)

Put \(e=E_b\). Since \(K_n(b)=-S_2e\), multiply the scalar row
of (31) by \(e\). Its polynomial factor at the first clock is
\[
      \rho_b^*(X)\coloneqq \frac{3D f_n(X)-eC_n(X)}{X-b}.
                                                              \tag{38}
\]
Indeed \(3S_2D f_n+C_nK_n=2H_0Q\) rewrites the numerator
\(C_n K_n[X,b]-2H_0Q_T\) as \((-S_2)\rho_b^*(X)\).
Use \(L=\rho_b^*(y)\Omega_T(z)+e C_n(y)N(y,z)\);
this is \(6D^2\) times the actual scalar equation (6).
The compatibility is still \((8H_0e/D)\det(r_X,r_{R_T})\),
now with the actual \(R_T=R_b\). Its exact monomial coefficient
division by \(e\) precedes inserting this terminal model, just as
in (31). No interchange of old labels or physical rows is used.

The old-degree caps of \(L\) and the monomial compatibility
numerators are nine and six. Inserting \(R_b\) adds at most
two to the latter. The coefficients of \(P\) have old degree
at most five, so the old cap of \(F\) is eleven. Thus the
common inner determinant (32) has old cap \(34\) and
first-clock cap eight, and the padded outer resultant has
old cap \(2\cdot34+8\cdot11=156\).
Its degree-156 coefficient separates.

To obtain the exact factor at the forbidden \(e=0\) family,
use the ideal \((e,\rho_b^*)\). The leading coefficient of
\(\rho_b^*\) is \(D[X^2]K_n\), a unit locally at each factor of \(e\).
Modulo \(e\) the old interpolation and primitive numerators for
any model \(P\) satisfy
\(I_n\equiv-DP(b)Q_T\) and
\(U_n\equiv-DP(b)K_n/(X-b)\). The normalization identity
for \(\rho_b^*\), using \(K_n(b)=0\bmod e\), gives
\[
                B_n(P)\equiv DS_2P(b)\rho_b^* \pmod e .
\]
The \(DS_2(a-1)^2\) divisor of \(B_n\) is a unit there.
Thus \(F\) and every \(z\)-coefficient of \(L\) are in
\((e,\rho_b^*)\). The two scalar rows put \(\mathscr E\)
in \((e,\rho_b^*)^2\); no such membership for the compatibility
rows is required. Apply the common monic-factor lemma with
degree two and ideal powers one and two, obtaining \(e^4\) in
the outer resultant.

#### The other local factors and the exact real lifts

The common old-centre identities give \(H_0^4\).
At \(G_a=0\) centre at \(y=a\). Since \(P(a)=0\),
\(I_n(a)=Q_T(a)=0\), and \(C_n(a)=-(a-2)G_a\), the first polynomial
and all scalar \(z\)-coefficients belong to \((G_a,y-a)\).
The same local count gives \(G_a^2\). At \(t=a-2\) instead
use \(y_*\) of (35), which equals \(a\bmod t\), and differs from
\(4-a\) by a multiple of \(t^2\). The identities
\(I_n(a)=Q_T(a)=0\) again give the extra \(t\) for the first and
scalar constant terms at \(y_*\); the compatibility keeps order
two. The termwise \((1,4)\) count with weight two and
\((1,2)\) count with weight one therefore give \(t^{10}\).
These row divisibilities are checked symbolically under the
terminal-\(b\) normalization, not inferred from a symmetry.

The removals
\((a-1)^{12}(a-2)^{10}(a-3)^4G_a^2E_b^4\)
leave degree 108. The reduced values at the three linear poles
separate. Its remainder modulo \(E_b\) separates at all three
real \(E_b\)-root boxes, certifying exact multiplicity four
there. Those parameters violate the old \(K(b)\ne0\) guard
and are not restored. Restore all five exact \(G_a=0\) fibres
instead, checking the reduced remainder on each and using
\(F/(y-a)\) only there. Every ordinary box lifts the full first
polynomial; no near-old collision is discarded.

The complete real cover has 68 ordinary and five restored old
boxes. The 141 first-clock boxes give 20 inner cuts; the
other 121 give 240 second-clock boxes. Each fails an actual
early equation on the cardinal pair (33) with \(R_b\), or the
compatibility. All 260 cuts exceed \(2^{-13}\). Neither the
identity of the third clock nor \(V_z\ne0\) is needed, so both
middle orders in this specified regular sole-mask \(T=b,\tau=1\)
role are excluded. This says nothing about the other \(T=b\)
penultimate or unrestricted width.

Run \(\texttt{sdirk16-affine-masked-terminal-hankel.py --old-penultimate-early-b-one}\).
The opt-in uses the same formal row bank, sealed head, projection,
and directed lifts; all earlier modes are unchanged.

### Regular sole mask at \(b\) with old penultimate \(a\)

Keep the same regular real affine fixed-head sole-mask hypotheses.
Here \(T=b,\ \tau=a,\ d=1\), with two non-old starts \(y,z\).
The only possible live orders are \(y,z,1,w,a,b\) and \(y,z,w,1,a,b\).
In both, the actual old penultimate model is represented by
\(P=V_b(1)R_a-R_a(1)V_b\). Use \(F=\widetilde B_P\) without an
\(E_b\) quotient. Its old degree is at most nine: \(P\) has old degree
at most three, and the normalized monomial bank has old cap six.

Keep the terminal-\(b\) formula (38) for \(L\) and the compatibility
\(R=(8H_0e/D)\det(r_X,r_{R_b})\), not the one using \(R_a\).
The caps of \(L,R\) in the old parameter remain nine and eight,
so the inner determinant (32) has old cap \(34\) and first-clock cap
eight. The degree-\(140\) coefficient of the outer projection
separates, attaining its cap \(2\cdot34+8\cdot9\).

The \(E_b^4\) proof for the other \(T=b\) role applies to this
unquotiented \(F\): modulo \(e=E_b\),
\(B_n(P)\equiv DS_2P(b)\rho_b^*\) held for every monomial model,
not from vanishing at any specified remaining old label. Thus
the two scalar rows and \(F\) again give the same local ideal
powers \(2,1\) for \(\mathscr E,F\) at the monic quadratic
obtained from \(\rho_b^*\). This uses the actual (38) and its
unit leading coefficient modulo \(e\).

At \(G_1=0\) use \(Y=y-1\). We have
\(C_n(1)=(a-3)S_2G_1\) and \(P(1)=I_n(1)=Q_T(1)=0\).
Consequently \(F\in(G_1,Y)\) and all \(z\)-coefficients of
\(L\) are in \((G_1,Y)\). The latter uses
\(\rho_b^*=(C_nK_n[X,b]-2H_0Q_T)/(-S_2)\), whose denominator
is a unit at \(G_1=0\). The local factor lemma with powers one
and two gives \(G_1^2\).

The common \(H_0^4\) argument still applies. At \(t=a-3\),
\(C_{n,1}(3)=-24\), \(y_*-1\in(t)\), and
\(y_*-(4-a)\in(t)\) for the exact zero \(y_*\) of \(C_n\).
At \(y_*\), the constant evaluations of \(F,L\) have
\(H_0 I_n(y_*),H_0Q_T(y_*)\) as respective factors,
with unit denominators, and both gain the second \(t\) from their zero
at \(1\). The compatibility keeps its first \(t\) from
the common centre \(4-a\). The replay verifies all three
memberships with the terminal-\(b\) coefficients after clearing
only powers of the unit slope. With \(Y=y-y_*\) this gives
\(F\in(t^2,Y)\) and \(\mathscr E\in(t^2,Y)^2(t,Y)^2\).
The same two termwise Sylvester counts with weight one as in
the preceding \(d=1\) role give \(t^6\).

Divide only the verified factors
\((a-1)^{12}(a-2)^8(a-3)^6G_1^2E_b^4\), leaving degree \(98\).
The three linear poles are forbidden and the reduced values
there separate. Its exact remainder modulo \(E_b\) separates
on the three distinct real \(E_b\) boxes, which are not restored.
In contrast, both exact \(G_1=0\) parameters are eligible for
the real lift. The reduced linear remainder separates on them;
restore those parameter fibres using \(F/(y-1)\) there alone.
All ordinary boxes use the full \(F\), including any near
an old clock.

There are 54 ordinary and two restored old boxes, 110 first-clock
boxes and 19 inner cuts. The other 91 first-clock boxes lift to
178 second-clock boxes; every one fails at least one actual row
on the nonzero cardinal pair (33) with the terminal \(R_b\), or
its compatibility. Together the 197 cuts exceed \(2^{-14}\).
No second-tap or \(V_z\ne0\) assumption is added, and none of the
tests makes a choice between the two middle orders.

Run `sdirk16-affine-masked-terminal-hankel.py --old-penultimate-early-b-a`.
It reuses the same sealed head, formal bank and directed covers.
The default and all five prior early-row modes are unchanged.
The six roles now exhaust the old-penultimate part of this
regular affine fixed-head sole-mask chart with an old terminal
and two non-old starts. No unrestricted stage-count conclusion
follows.

### Regular non-old penultimate: project the penultimate clock first

The nonsingular Hankel matrix also gives finiteness when the penultimate
is the third non-old label \(w\). In this part require \(\gamma\ne0\)
and all the old defect values nonzero, but no leading-coefficient guard
on a lifted clock. Keep the true corrected-mean and moment hypotheses
used above. The following uses (7)–(8), not another cut deduced from a
vanishing model-row pivot.

For the normalized penultimate model \(P_*\), equation (2) still holds.
At the two unmasked old labels other than \(T\), its actual mean is
zero, so \(Q_T\) divides \(P_*\). Write \(P_*=Q_T H_*\).
The interpolant is \(Q_T H_*(T)/k\); thus the two first zero means give
\(H_*(x)=u_x H_*(T)/k\) for \(x=y,z\), after cancelling the two exact
old factors. If \(H_*(T)=0\), the three distinct roots \(T,y,z\) force
the degree-at-most-two \(H_*\) to vanish, contradicting the actual
nonzero penultimate mean. Normalize \(H(T)=1\). Define
\[
 \widehat H_w(X)\coloneqq
 (1,X,X^2)\operatorname{adj}(\mathsf H_T)(1,w,w^2)^\mathsf T .
 \tag{9}
\]
Indeed the first three model moments of \(Q_TH\) are a common
nonzero scalar times \((1,w,w^2)\), by the actual one-site penultimate
mean and its nonzero pooled weight. Thus
\(H=\widehat H_w/\widehat H_w(T)\) and \(\widehat H_w(T)\ne0\).
Inverting no lifted pivot, one obtains two necessary equations:
\[
 \begin{aligned}
 \mathscr G(w)&\coloneqq\Delta_T(Q_T\widehat H_w)=0,
   &\Delta_T(G)&\coloneqq\mathcal M((X-T)(J-I)G),\\
 \mathscr Y(y,w)&\coloneqq
 \frac{kC(y)\widehat H_w(y)+f(y)\widehat H_w(T)}{y-T}=0.
 \end{aligned}
 \tag{10}
\]
The first is the paid primitive difference: it vanishes on
\(R_\tau+\eta V_T\), since the differences of the first two moments
of \(JF\) and \(F\) are zero on \(R_\tau\) and are proportional to
\((1,T)\) on \(V_T\). The second follows from \(u_y=kH(y)\)
and the actual first calibration. Its numerator vanishes at \(y=T\)
identically because \(kC(T)+f(T)=0\). The quotient in (10) is polynomial,
not a division of a candidate interval. The first equation has degree
at most two in \(w\), and the second has degree at most two in each
of \(y,w\). Unlike the rank-one quartic in the zero-old-defect
companion, this dual projection never divides by \(L_0\) or \(L_1\),
so their common-zero fibres are not lost.

With \(U=\mathcal M(Q(X-y)(X-w))\) and
\(V=\mathcal M(XQ(X-y)(X-w))\), the remaining clock is \(z=V/U\):
the scalar hull has zero moment, and \(U=D_z\ne0\) on an actual frame.
Use the genuine compatibility \(\mathscr R_T=\det(r_X,r_{R_T})\)
from (7)–(8). Both rows annihilate the vector
\(((z-y)V_z,\delta)\), which is nonzero even if the strict second
coefficient vanishes: \(C_zV_z+\delta=\gamma Q(z)\ne0\).
Thus
\[
                    \mathscr P(y,w)\coloneqq U^2\mathscr R_T(y,V/U)=0
 \tag{11}
\]
is a necessary polynomial equation. The coefficients of
\(\mathscr R_T\) have \(y\)-degree at most four and its \(z\)-degree
is at most two; \(U,V\) are bilinear in \(y,w\). Hence
\(\mathscr P\) has degree at most six in \(y\) and two in \(w\).
No claim is made that (11) alone removes a common-zero model pair.

### Nonidentity does not require a physical sample or a leading-coefficient guard

For each of the three terminal choices take the padded resultant
of \(\mathscr Y,\mathscr P\) in \(y\), using degrees \(2,6\).
It has degree at most 16 in \(w\). Take its padded resultant in
\(w\) against \(\mathscr G\), using degrees \(16,2\).
This gives a rational function of \(a\) over the same exact sealed
coefficient field \(\mathbb K\). The only rational-function divisors
are the affine entrance and model divisors already guarded
(\(D\), \(K(a)\), the distinct old differences, \(K(i)\) and \(\gamma\));
the adjugate, monic exact quotient in (10), polynomial homogenization
and both padded determinants add none. In particular neither a
leading coefficient of a specialized polynomial nor a terminal or
penultimate pivot is divided out at an eligible \(a\).
Any genuine finite \(y,w\) gives a common-root evaluation vector at
each padded specialization, even at an actual degree drop.

At exact \(a=0\) the replay checks that the leading coefficient of
\(\mathscr G\) is nonzero and that the leading \(y\)-coefficient of
\(\mathscr Y\) is a unit modulo \(\mathscr G\), by its nonzero quadratic
norm. This permits using two quadratic multiplication determinants
**only to evaluate at that sample**. The determinant of multiplication
by (11) in the monic \(y\)-quadratic, then its norm in the monic
\(w\)-quadratic, is the double padded resultant up to nonzero factors:
these factors are powers of the sampled leading coefficients.
All three iterated norms separate by more than \(2^{53}\) in the
exact head box. Thus the rational functions are not identically
zero and restrict eligible \(a\) to finite sets. The sample is not
an admissibility test and no division permitted at the sample has
been carried into a physical fibre.

### Finite first and penultimate clocks even at lower degrees

For a fixed eligible \(a\), the polynomial \(\mathscr G\) cannot be
identically zero: the functional \(\Delta_T\) on \(Q_T\mathcal P_2\)
is nonzero, and multiplication by the invertible adjugate in (9)
does not annihilate its row. In fact the real covers of
\(\Delta_T(Q)\), of degrees \(2,3,3\) for the three terminal choices,
have \(2+3+3\) boxes, and \(\Delta_T(XQ)\) separates on each by more
than \(1/4\). Thus at least one of these two evaluations is nonzero
on every real eligible parameter. Both arguments \(Q,XQ\) belong
to \(Q_T\mathcal P_2\). There are consequently at most two real
\(w\)'s, allowing degree drops in \(\mathscr G\).

For fixed eligible \(a,w\), suppose \(\mathscr Y\) were identically
zero. Then \(f+kCH=0\) as a polynomial. A nonzero constant \(C\)
is impossible here because \(\deg f=3\), from \(\gamma\ne0\);
\(C\equiv0\) contradicts the actual first calibration. If \(C\) is
affine nonconstant, \(f+CK=\gamma Q\) shows that its unique root
is an old label \(i\). In that case the forced quadratic is
\[
                   kH=K-\gamma(Q/(X-i))/[X]C .
\]
At \(i=T\) this contradicts \(H(T)=1\), since \(Q_T(T)\ne0\).
For \(i\ne T\) the replay covers the \(2+5+3\) old-root parameter
boxes of \(C(1),C(a),C(b)\) after the already guarded affine factors
are removed. The exact numerator factors are checked symbolically.
At all twenty choices of \(i\ne T\) the necessary evaluation
\(\Delta_T(Q_T[K-\gamma(Q/(X-i))/[X]C])\) separates by more than
\(1/5\). Thus \(\mathscr Y\) is nonzero at every true eligible \(a,w\);
whether quadratic, linear, or constant it has at most two real
first clocks. Scalar precision then fixes \(z\) uniquely.
This completes finite **ordered clocks** for nonsingular \(H_T\)
and non-old penultimate, with no inference about taps or existence.

### The primitive normalization cannot drop rank

**Scope.** In the regular affine sole-terminal-mask chart above, take the
penultimate clock \(w\) to be non-old and the first two clocks \(y,z\) to
be non-old. Keep the regular affine entrance with
\(\gamma K(1)K(a)K(b)\ne0\), the distinct old clocks \(1,a,b=2a-1\),
and the nonsingular \(\mathsf H_T\) branch. The complementary intersection
\(a=5/3\) is separate. Then
\[
           D_*\coloneqq\Delta_T(XQ)-y\Delta_T(Q)\ne0 .
\]
This removes only the vanishing primitive normalization in this chart.
It excludes no frame with \(D_*\ne0\) and gives no unrestricted stage bound.

Normalize the actual penultimate factor as \(H(T)=1\), as in (9).
Its first zero mean and the actual first calibration give
\[
 \rho(X)\coloneqq\frac{-f(X)/k-C(X)}{X-T}
     =\frac{C(X)K[X,T]-\gamma Q_T(X)}{k},\qquad
 H(X)=1+(X-T)\bigl[\rho(y)/C(y)+\theta(X-y)\bigr].
\]
The second expression for \(\rho\) follows from \(f+CK=\gamma Q\)
and proves that this is an exact polynomial quotient. The existing
paid relation \(\Delta_T(Q_TH)=0\) reads
\(C(y)D_*\theta+E_*=0\), where, writing
\(d_0=\Delta_T(Q_T),d_1=\Delta_T(Q),d_2=\Delta_T(XQ)\),
\[
                         E_*\coloneqq C(y)d_0+\rho(y)d_1 .
\]
If \(D_*=0\), the existing \(2+3+3\) common-zero guard on
\((d_1,d_2)\) gives \(d_1\ne0\), so \(y=d_2/d_1\) and \(E_*=0\).
In particular no lifted \(d_1=0\) fibre is assumed away.

Use the affine formulas with \(D=a^3-7a^2+10a-2\),
\(S_2=a^2-4a+2\), \(h_0=(a-3)(a-2)^2(a-1)^3\);
put \(K_n=2DK,\ C_n=3S_2D C,\ k_n=K_n(T)\),
and \(\rho_n=k_n(3S_2D)\rho\).
These are polynomials in the clock and old parameter. In particular
\(\rho_n=C_n K_n[X,T]-2h_0Q_T\) because
\((2D)(3S_2D)\gamma=2h_0\). Write \(c_0,c_1\) and
\(\rho_0,\rho_1,\rho_2\) for the coefficients of \(C_n,\rho_n\).
At \(y=d_2/d_1\) the polynomial
\[
 \mathcal E_T\coloneqq
 k_n d_0(c_0d_1+c_1d_2)
       +\rho_0d_1^2+\rho_1d_1d_2+\rho_2d_2^2
\]
is exactly \(k_n(3S_2D)d_1 E_*\). The companion carries out this
construction over the rational polynomial ring in \(a\) and the
seven formal moments. It divides \(\mathcal E_T\) exactly by
\(D,\ D S_2,\ S_2\) for \(T=1,a,b\), respectively. Those factors are
already nonzero in the genuine affine entrance, and no other
factor, leading coefficient or specialized root is divided out.
The resulting degrees in \(a\) are \(9,8,11\).

The signed Bernstein covers have \(7+6+5\) real parameter boxes in
the verified sealed head enclosure. On every box the replay separates
the old-family divisors and \(d_1\), reconstructs \(y=d_2/d_1\),
and checks \(C(y)\ne0\) and the nonzero Hankel determinant.
All true second clocks satisfy the already paid first-mask
polynomial (6). At each lifted first clock its quadratic leading
coefficient is separated and its discriminant has positive lower
bound. Both roots are enclosed by the directed quadratic formula
and separated from each other and the old and first clocks. No
degree-drop or real root is omitted. The genuine second-row
compatibility \(\det(r_X,r_{R_T})\) separates from zero by more
than \(1/4\) on all 36 boxes. This contradicts (7)–(8) and
finishes the \(D_*=0\) branch without the penultimate mesh or the
third-row projection.

### The penultimate mean determines the second clock

Continue the same affine sole-terminal-mask, non-old-penultimate
chart, with \(H(T)=1\), \(k=K(T)\), \(C(y)\ne0\), and the now
established \(D_*\ne0\). The second clock is a rational function
of \(a,y,T\), without using the third row, the second strict tap,
or the value of the penultimate clock.

Use the quadratic \(\Omega\) from the **full** old hull \(Q\), not
the terminal-dependent \(\Omega_T\) in (6). If \(q_j=\mathcal M(X^jQ)\),
then \(\Omega(x)=(q_2-xq_1)^2-(q_1-xq_0)(q_3-xq_2)\).
At any one of the three true non-old clocks \(x\), multiplication
by \(X-x\) after the old hull leaves the other two clocks \(v,s\).
The two-node determinant gives \(\Omega(x)=D_vD_s\) for the
nonzero scalar cardinal numerators \(D_\bullet\). Consequently
\(u_x\Omega(y)=u_y\Omega(x)\) holds at all three of \(y,z,w\),
including the actual penultimate clock, irrespective of chronology.

Using the first calibration \(C(y)u_y=-f(y)\), the polynomial
\[
 \mathcal C_y(X)\coloneqq
       k C(y)\Omega(y) H(X)+f(y)\Omega(X)
\]
has value \(C(y)\Omega(y)[kH(x)-u_x]\) at each of those clocks.
The actual penultimate mean is zero at \(y,z\) and nonzero at
\(w\); its value there is a common nonzero rescaling of
\(Q_T(x)[H(x)-u_x/k]\). Thus \(\mathcal C_y\) has the distinct
roots \(y,z\) and does not vanish at \(w\). Since its degree is
at most two, it is exactly \(\beta(X-y)(X-z)\), where \(\beta\ne0\).
This support argument is what rules out an identically zero
second-clock calibration, not a numerical degree test.

The coefficient of \(X^2\) in \(H\) is \(\theta\). The paid
relation \(C(y)D_*\theta+E_*=0\) therefore gives
\[
 \mathscr A(y)\coloneqq f(y)D_*[X^2]\Omega-k\Omega(y)E_*
       =D_*\beta\ne0,\qquad
 \varphi(y)\coloneqq
     \frac{k C(y)\Omega(y)+f(y)\Omega(T)}{y-T}.
 \tag{11a}
\]
The quotient in \(\varphi\) is polynomial by \(f(T)+kC(T)=0\).
Evaluating the factored \(\mathcal C_y\) at \(T\), and using the
true \(y-T\ne0\), gives
\[
                 z=T+\frac{D_*\varphi(y)}{\mathscr A(y)} .
 \tag{11b}
\]
Here \(\varphi(y)\ne0\) as well because \(z\ne T\).
The degree in \(y\) of \(\varphi\) is at most two. In \(\mathscr A\)
the fourth-degree terms cancel: \([y^2]\rho=-[X^3]f/k\)
and \(D_*=d_2-yd_1\). Thus both the numerator
\(T\mathscr A+D_*\varphi\) and the denominator in (11b) have
degree at most three in \(y\). There is no additional leading
coefficient or exceptional scalar fibre to check. This is a
rational reconstruction of actual frames, not an exclusion.

### A paid third-row cut from the normalized penultimate model

Continue the regular sole-terminal-mask chart with non-old penultimate \(w\).
The two possible third live labels are the two nonterminal old labels, both
unmasked. Let \(H^*\) be any polynomial of degree at most two proportional
to the actual normalized \(H\), so \(H=H^*/H^*(T)\) with \(H^*(T)\ne0\).
No condition on the second strict coefficient is needed here. Define
\[
 \begin{aligned}
 V_1(X)&\coloneqq\frac{H^*(T)K(X)-kH^*(X)}{X-T},\\
 \ell&\coloneqq\gamma H^*(T)Q_T(z)-C(z)V_1(z),\qquad
 h\coloneqq-(z-y)V_1(z).
 \end{aligned}
 \tag{12}
\]
The quotient is exact because \(k=K(T)\). Since the penultimate correction
gives \(u_z=kH(z)\), these numbers are
\[
  (\ell,h)=\frac{H^*(T)}{z-T}\bigl(\delta,-(z-y)V_z\bigr),
  \qquad \delta=((S-I)\mathbf V)_z .
\]
This uses a true non-old clock, so \(z\ne T\), and is valid for a zero
strict tap as well. Neither \(r_X\) nor \(r_{R_T}\) has to be a nonzero
pivot to use the comparison.

The actual paid input
\(\ell(X-y)\mathbf V+h(S-I)\mathbf V\) has zero means on both first
rows. Its model is \(F=\ell(X-y)K+h f\), with \(f=(J-I)K\).
At the actual third clock \(i\), its primitive mean equals its own
mean, since both earlier entries vanish and the diagonal is one.
On this unmasked old site \(F(i)=K(i)[\ell(i-y)-hC(i)]\).
Comparing the corrected primitive with the normalized terminal mean
at \(y\) and then at \(i\), and cancelling \(1-u_i/K(i)\ne0\), gives
\[
 B_R(y)((J-I)F)(i)-R_T(i)B_{JF}(y)=0,\qquad B_R=B_{R_T}.
\]
Indeed the two corrected means at \(y\) are their \(B(y)\) coefficients
times \(V_y\ne0\), and the one-dimensional correction line is the same
for both. For an explicit cut use \(p_X=X+B_{J(XK)}\).
The identities \(B_K=B_{JK}=-1\) and
\(B_{(J-I)^2K}=1-p_X\) from the shared early-row model imply
\(B_{JF}(y)=\ell p_X(y)+h(1-p_X(y))\). Thus the paid cut is
\[
 \begin{split}
 0={}& B_R(y)\bigl[
       \ell\bigl((J-I)(XK)(i)-y f(i)\bigr)+h(J-I)^2K(i)\bigr]\\
 &\hspace{0.4in}
       -R_T(i)\bigl[\ell p_X(y)+h(1-p_X(y))\bigr].
 \end{split}
 \tag{13}
\]
This is quadratic in \(z\) for fixed \(y,H^*\), independent of
\(\Omega\), and uses no fit for the second strict coefficient.

### Exclude the two sealed mesh values for the penultimate clock

Assume now \(w=r\) is one of the two fixed old-normalized mesh values
\(\rho,\sigma\), and put \(s\) for the other. This is a restriction on the
non-old penultimate, not an assumption that the remaining live labels
form the mesh. The exact identities of the same sealed head give
\[
 \mathcal M((X-1)(X-\rho)(X-\sigma)X^j)=0\quad(0\le j\le2),
 \qquad
 \varepsilon\coloneqq\mathcal M((X-1)(X-\rho)(X-\sigma)X^3)\ne0 .
\]
These imply the following precise quadrature statement. Let
\(\lambda_\xi\) be the \(\mathcal M\)-moment of the degree-two Lagrange
polynomial for a node \(\xi\in\{1,\rho,\sigma\}\). Polynomial division
by the monic cubic mesh hull shows
\[
 \mathcal M(P)=
 \sum_{\xi\in\{1,\rho,\sigma\}}\lambda_\xi P(\xi)
       +\varepsilon [X^6]P,\qquad \deg P\le6 .
 \tag{14}
\]
Indeed the remainder has degree at most two. Only the leading cubic
coefficient of the quotient can contribute a nonzero moment of the
discarded multiple. Thus the three-node rule is exact through degree
five; it is not used as an exact degree-six rule or as a positive
measure. The two mesh nodes are distinct from each other and from
\(1\); their required weights and \(\lambda_1\) separate in the sealed
head enclosure. If \(s\) were either other old label, the actual full
degree-six hull would contain all three mesh factors, using \(w=r\).
Its moment would then be \(\varepsilon\ne0\), contradicting scalar
precision. In particular \(Q_T(s)\ne0\).

The actual penultimate mean is supported at \(r\), so
\(\mathcal M((X-r)^jQ_T H)=0\) for \(j=1,2\).
Write \(A=\lambda_1 Q_T(1)\), \(B=\lambda_s Q_T(s)\ne0\).
Using (14), the first moment gives
\(B H(s)=A(r-1)H(1)/(s-r)\); the second then gives
\(\varepsilon[X^2]H=-A(1-r)(1-s)H(1)\).
Here the degree-six residual matters: its coefficient is precisely
\([X^2]H\), by the monic factors \(Q_T\) and \((X-r)^2\).

For a side terminal \(T=a\) or \(b\), \(Q_T(1)=0\), so these identities
force \(H\) to be affine with root \(s\). Thus use \(H^*=X-s\)
and \(T\ne s\) follows from \(H(T)=1\). For \(T=1\), \(H(1)=1\)
and the same identities give the polynomial-in-\(a\) representative
\[
 H^*(X)\coloneqq B+(X-1)\left[
 \frac{A(r-1)/(s-r)-B}{s-1}
       -\frac{AB(1-r)(1-s)}{\varepsilon}(X-s)\right].
 \tag{15}
\]
It is \(BH\), and its normalization value is \(B\ne0\).
No division by a small interval in the parameter \(a\) is involved in
(15). Divisors are the distinct mesh gaps and the nonzero sealed
residual.

The paid equation \(\Delta_T(Q_T H^*)=0\) is now a single polynomial
of degree at most six in \(a\) for terminal \(1\), and at most two for
the two side terminals. For each retained \(a\) the first calibration
gives the same polynomial quotient as in (10), replacing
\(\widehat H_w\) by \(H^*\); it is quadratic in \(y\).
Finally \(z=\mathcal M(XQ(X-y)(X-r))/\mathcal M(Q(X-y)(X-r))\),
whose denominator is the genuine nonzero \(D_z\).
Each actual third clock is one of the two old labels other than \(T\),
so it must pass the paid cut (13).

The exact replay covers \(4+2\) parameter boxes at terminal \(1\)
and \(2+2\) at each side terminal, in the two mesh choices respectively.
All projected \(a\)-leading coefficients separate. It verifies the
old-family and interpolation divisors, nonzero \(H^*(T)\), quadratic
leading coefficients and completeness of the directed quadratic
lifts. Two negative discriminants leave no real \(y\).
For the 24 remaining ordered \(y,z\) lifts the scalar lift divisor
also separates, and both possible old third-row cuts separate by more
than \(1/64\), for 48 cuts altogether. No candidate is removed because a
clock difference is small, and no assumption of a nonzero second tap
is made. This excludes exactly the six mesh-penultimate choices under
the regular, sole-terminal-mask hypotheses. Other regular fibres and
the unrestricted stage bound are not decided.

### A nonzero paid old-third row and a rational second-clock projection

Keep the regular affine fixed-head chart with old terminal \(T\),
two non-old first live clocks, and \(a\ne5/3\). Assume the actual
third clock \(i\) is old and unmasked, and \(B_{R_T}(y)\ne0\).
The argument applies to any mask inventory or penultimate type
under these guards, and to either value of the second strict tap.
The later sole-terminal-mask applications have narrower hypotheses.

Write \(f=(J-I)K\), \(\Delta=z-y\), \(\delta=((S-I)\mathbf V)_z\),
\(R=R_T\), \(B=B_{R_T}(y)\), and \(p=p_X(y)\) from (8).
For a sole terminal mask, \(B\ne0\) is automatic: the actual
terminal correction at \(T\) is \(1/q_T\ne0\) and the common
pure line has \(Z_y=-V_y\ne0\). With no mask it follows instead
from the [opposite two old evaluations](SDIRK16-OLD-TERMINAL-OFF-MASK.md#the-terminal-corrected-coefficient-cannot-vanish):
the terminal correction cannot vanish at both unmasked nonterminal
old labels. That test is independent of the penultimate placement.

Consider the two actual old-null length-three inputs
\((X-y)\mathbf V\) and \((S-I)\mathbf V\), with models \((X-y)K\)
and \(f\). Both first means are zero, and their second means are
\(\Delta V_z\) and \(\delta\). Their two actual primitive model
corrections at the first row use \(B_{J((X-y)K)}(y)=p\) and
\(B_{Jf}(y)=1-p\), as in (13).
At the actual old third clock the primitive of either input with
model \(F\) gains exactly \(S_{iz}\) times its second mean,
since its first mean is zero. Its corrected value there is
\[
 (S\mathbf v_F)_i-(1-u_i/K(i))JF(i)
       =-B_{JF}(y)Z_i,\qquad
 Z_i=(1-u_i/K(i))R(i)/B .
\]
The two input values at \(i\) before this gain are
\((1-u_i/K(i))F(i)\), using \(f(i)=-C(i)K(i)\) for the second
input. Consequently
\[
 \begin{aligned}
 A_i&\coloneqq B\bigl((J-I)(XK)(i)-y f(i)\bigr)-R(i)p,\\
 B_i&\coloneqq B(J-I)^2K(i)-R(i)(1-p),\\
 (A_i,B_i)&=\frac{B\,S_{iz}}{1-u_i/K(i)}\,(\Delta V_z,\delta).
 \end{aligned}
 \tag{16}
\]
The denominator is legitimate because \(i\) is unmasked. This is a
receipt identity for an actual physical tap, not just a model
annihilator. The pair on its right cannot vanish:
\(C(z)V_z+\delta=\gamma Q(z)\ne0\) and \(\Delta\ne0\).

The zero-tap swap rules out \(S_{iz}=0\). In the actual unprotected
reverse block the fresh part \(L_{ff}\) of the primitive satisfies
\(S=N L_{ff}N^{-1}\), where \(N\) is the invertible diagonal matrix
of fresh shares. Thus \(S_{iz}=0\) makes the corresponding physical
fresh entry zero. The reversed entry is zero by triangularity.
Swapping the consecutive fresh rows \(z,i\) and their columns
preserves lower triangularity, with all three old rows still first.

This swap has a physical realization in the virtual forward tableau.
Place its protected forward suffix rows before the unprotected suffix
rows. Each protected row has no incoming dependency from any other
suffix row, protected or unprotected; its self diagonal and incoming
head feed are unchanged. Its possible outgoing dependencies to
unprotected suffix rows now go to later rows; it has no outgoing
dependency to the earlier head, and the protected rows have no
off-diagonal dependencies on each other. The head is fixed. Under the
suffix permutation \(P\), the actual feed
\((E_fJ_f-B_fE_f)D\) becomes
\(P(E_fJ_f-B_fE_f)D\) with \(E_f'=PE_f\) and \(B_f'=PB_fP^\mathsf T\).
The protected clock and twin identities are only relabeled. In this
order the two unprotected rows are adjacent physically; the zero
reverse entry gives the opposite forward entry zero by weighted
adjoint and their nonzero physical weights. Their forward permutation
therefore preserves a causal tableau and all ordinary order conditions.

Equivalently, on the actual cropped reverse coordinates, their
permutation conjugates the primitive and literal clock matrix and
permutes the means, fresh shares and weights accordingly. All paid
moments are unchanged; the nonzero grouped defect mean and absence
of a length-three pure mean kernel are invariant. The old family,
protective isolation and exact feed are unchanged. The mask depends
only on the values attached to each label, so the inventory is
unchanged and neither endpoint changes position.
The permuted chart now has a non-old first live clock \(y\) and an
old second live clock \(i\), contrary to the affine first-non-old,
second-old case of the [two-new-starts theorem](SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md#affine-old-terminal-with-a-non-old-first-and-an-old-second).
That theorem has the same physical fixed-head, order-ten, nonzero
mean, no-short-kernel and feed/share/adjoint guards, and allows every
mask and penultimate type. Thus \(S_{iz}\ne0\), and (16) gives a
nonzero third row \(r_i=(-B_i,A_i)\).

### Linear elimination in the second clock

The actual rows \(r_X,r_R,r_i\) annihilate the same nonzero pair
\((\Delta V_z,\delta)\). For fixed \(a,y,T,i\), the equations
\[
              \det(r_X,r_i)=0,\qquad \det(r_R,r_i)=0                 \tag{17}
\]
are affine in \(z\): the third row in (16) is independent of \(z\).
In the shifted variable \(\nu=z-y-2\) their intercepts and slopes
have degree at most four in \(y\). This follows since \(A_i,B_i\)
have degrees at most three and two, the constant terms of the
two early rows in \(\nu\) are affine in \(y\), their first slopes
are constant and their second slopes are quadratic. If either
linear equation is not identically zero, its slope at an actual
eligible frame cannot vanish. It determines \(z\) rationally
without any nested elimination; the other equation gives a
polynomial consistency check in the first clock.

Suppose both determinants are identically zero in \(z\). Each
coefficient row of the two early rows is then on the line of
\(r_i\). The first coordinate of the \(z\)-slope of \(r_X\) is
\(p_2\ne0\). At the **formal** point \(z_0=2(a+1)-y\), \(L_X=0\),
so \(H_X=0\) there as well. If \(B'_{R_T}(a+1)=0\), then \(L_R=0\)
at \(z_0\), so both rows would vanish there, contrary to the
[algebraic common-zero guard](sdirk16-affine-linked-no-common-row-zero.py).
This applies to every real lift of those algebraic row equations,
including collisions at \(z_0\); it does not use the separate
physical theorem that \(r_X\) is nonzero at the actual second clock.

Write \(R=R_T\), \(B=B_R\), \(p=p_X\), and let \(U_{R,1}\) and
\(U_{X,1}\) denote the coefficients of \(X\) in \(U_R/\gamma\) and
\(U_{J(XK)}/\gamma\), respectively. Proportionality of the two slopes
requires
\[
 \mathscr S(y)\coloneqq
 p_2\bigl(U_{R,1}+B(y)\bigr)-B_2\bigl(U_{X,1}+p(y)\bigr)=0 .
 \tag{18}
\]
The first-clock projection simplifies before any elimination. With
\(v_j(a)\) the five monomial polynomials of the existing
centre derivative \(B'(a+1)\), put
\[
 H_0\coloneqq(a-3)(a-2)^2(a-1)^3,\qquad
 V_R\coloneqq\sum_{j=0}^4 v_j(a)[X^j]R,\qquad
 \ell_R\coloneqq\sum_{j=0}^4 j![X^j]R,\qquad m\coloneqq5-3a .
\]
The exact old interpolation and primitive quotient give
\[
 \frac{4 E_b H_0}{D}\,\mathscr S(y)
   =(3a-5)V_R(y+a-4)+H_0\ell_R .
 \tag{19}
\]
To verify this, use \(K_n=2DK\), \(C_n=3S_2D C\),
\(F_s=(a-1)^2S_2E_b\), and
\(F_s F_R=S_2E_b R(1)Q_1+2E_b R(a)Q_a-DR(b)Q_b\).
The numerator of the primitive quotient is
\(U_n=(K_n F_sF_R-2D F_sR)/Q\);
thus \(U_R/\gamma=3S_2D U_n/(2H_0 F_s)\) and
\(B_R=(C_nU_n-2H_0 F_sF_R)/(2H_0 F_s)\).
The companion substitutes each of the five monomials for \(R\)
and verifies the two coefficients in (19) formally. It also
verifies the \(p\) and \(U_{X,1}\) scales from the same model.
All denominators above are already guarded. In particular
\(V_R=H_0B'(a+1)/D\ne0\) by the preceding algebraic argument.

Now \(y=4-a+H_0\ell_R/(mV_R)\). The shared affine factorization
\(2E_b H_X(y,z_0)=(y+a-4)q(y)\) uses
\[
 q(Y)=mY^2+(12a^2-26a+10)Y-8a^3+12a^2+11a-15 .
\]
Since \(q(4-a)=-23a^3+115a^2-191a+105\) and
\(q'(4-a)=2m^2\), the old-parameter equations are simply
\[
 \ell_R=0
 \quad\hbox{or}\quad
 m V_R^2 q(4-a)+2m^2V_R H_0\ell_R+(H_0\ell_R)^2=0 .
 \tag{20}
\]
Their degrees for \(T=1,a,b\) are
\((0,12),(2,16),(2,16)\). There is no padded resultant or
numerical deletion of an a-root: all cancellations are
by the guarded old scales and \(mV_R\).
The signed Bernstein covers are \(0+6,\ 2+10,\ 2+10\) boxes;
\(mV_R\) separates on every box. Reconstruct \(y\) as above.
If the two affine equations were identities, the slope
\((p_2,U_{X,1}+p(y))\) would annihilate the actual pair.
By the receipt (16) this requires the direct value
\[
     p_2 A_i+(U_{X,1}+p(y)) B_i=0 .
\]
It separates by more than \(2^{-4}\) on all 60 tests
(two possible old \(i\ne T\) for each \(a,y\)). No second-clock
lift, mask calibration, or division by a formal \(z-z_0\) is used.
Thus the second clock is a rational graph at every eligible
actual frame: at least one fitted slope in (17) is nonzero.
Equivalently, if the two equations in \(\nu=z-y-2\) have
coefficients \((c_X,s_X),(c_R,s_R)\), then
\[
    \nu=-(s_X c_X+s_R c_R)/(s_X^2+s_R^2).
\]
This does not exclude the remaining regular frames or claim
any unrestricted stage bound.

### The remaining regular side-terminal, third-1 role is empty

**Scope.** Keep the real fixed-head causal six-site chart, its actual
feed/protected/adjoint and nonzero-share/distinctness hypotheses,
nonzero grouped defect mean and absence of a length-three pure
mean kernel. Use distinct affine old clocks \(1,a,b=2a-1\) with
\(\gamma K(1)K(a)K(b)\ne0\), separate \(a=5/3\), and take the sole
mask at the terminal \(T=a\). The first two live clocks \(y,z\)
and the penultimate \(w\) are non-old, and the actual third live
clock is \(1\). This role is impossible. No other terminal,
third-clock or mask role is excluded here.

Use the shared singular-Hankel and \(D_*=0\) exclusions, and normalize
the penultimate model \(Q_TH\) by \(H(T)=1\). After those shared
reductions the present result subsumes the previous \(V_z=0\)-only
result in this role; no sign or vanishing assumption on \(V_z\)
is used. The historical
[zero-response replay](sdirk16-affine-mask-side-second-defect.py)
is unchanged (SHA-256 \(\texttt{fe09e8bad42f4683cc20fe28c7a6703fc3e4f41baa2c0e16250dc4fdd36a4ed9}\)).

#### A quartic and a paid third-row quintic

With \(d_0,d_1,d_2,D_*,E_*,\rho,k\) as above, put
\[
 \begin{aligned}
 A_j&\coloneqq\mathcal M(X^jQ_T),& q_j&\coloneqq\mathcal M(X^jQ),\\
 a_j&\coloneqq C(y)A_j+\rho(y)q_j,&
 b_j&\coloneqq q_{j+1}-y q_j,&
 L_j&\coloneqq D_*a_j-E_*b_j .
 \end{aligned}
\]
The three \(L_j\) are the first three moments of \(Q_TH\) times
\(C(y)D_*\), so they are a common nonzero multiple of
\((1,w,w^2)\). Thus \(F\coloneqq L_0L_2-L_1^2=0\), and each
\(L_j\) has degree at most two in \(y\) by cancellation of the
highest \(\rho\)-terms. Set
\(M_z=L_0b_1-L_1b_0,\ N_z=L_0b_2-L_1b_1\).
Scalar completion at the actual sites gives \(M_z=L_0D_z\ne0\)
and \(z=N_z/M_z\).

For a reusable simplification of the third-row comparison, use
\[
 \begin{aligned}
 W&=D_*\bigl(\gamma Q_T(y)+C(y)K_2(z-y)\bigr)+k(z-y)E_*,\\
 D'&=D_*\bigl(\gamma C(y)Q_T[y,z]-\gamma C_1Q_T(y)
                   -C(y)C(z)K_2\bigr)-k C(z)E_*,
 \end{aligned}
\]
where \(C_j,K_j\) are clock-polynomial coefficients. Substituting
\(H\) and \(C(y)D_*H_2+E_*=0\) in the physical
\(V_z=K(z)-kH(z)\), \(\delta=\gamma Q(z)-C(z)V_z\),
gives
\[
 (W,D')=\frac{C(y)D_*}{(z-T)(z-y)}
                    ((z-y)V_z,\delta).
\]
Let \(U=a_0b_1-a_1b_0\), \(P_0=a_0a_2-a_1^2\),
\(B_0=a_2b_0-a_1b_1\). The exact scalar identities
\[
 M_z=D_*U,\qquad E_* N_z=D_*(D_*P_0-E_*B_0)-F
\]
remove the redundant normalization. In detail, write
\[
 \begin{aligned}
 \alpha&=A_0b_1-A_1b_0,& \beta&=A_2b_0-A_1b_1+y\alpha,\\
 S&=C(y)(A_0A_2-A_1^2)
       +\rho(y)(A_0q_2+A_2q_0-2A_1q_1-\alpha),\\
 G&=D_*\bigl(U K[y,T]+kS\bigr)-kE_*\beta,\\
 \overline W&=G+K_2(N_z-yM_z),\\
 \overline D&=\gamma\bigl(([X]Q_T+y)M_z+N_z\bigr)
                -K_2(C_0M_z+C_1N_z)-C_1G-kE_*U .
 \end{aligned}
\]
Here \(P_0-\rho U=C(y)S\) and \(B_0+yU=C(y)\beta\).
After substituting \(z=N_z/M_z\), direct expansion gives
\(M_zW=D_*C(y)\overline W-kF\) and
\(M_zD'=D_*C(y)\overline D+kC_1F\).
On an actual frame \((\overline W,\overline D)\) is therefore
proportional to the physical pair. The third-row receipt (16)
requires
\(B_i\overline W-A_i\overline D=0\), with \(i=1\).
The degrees of the two simplified coordinates in \(y\) are
at most three and two, so this condition has degree at most
five. No \(V_z\) is divided out. The rank-one and normalization
identities in this paragraph apply to every old terminal in
the same mask/penultimate setting.

#### Exact pole saturation for this role

The replay forms \(F\) and the quintic in a rational polynomial
ring before enclosing the sealed moments. Put \(K_n=2DK,\ C_n=(3S_2D)C\),
\(H_0=(a-3)(a-2)^2(a-1)^3\),
\(E_b=4a^3-24a^2+39a-17\), and \(F_s=(a-1)^2S_2E_b\).
For a model \(R\) with old interpolant \(F_R\), the exact
interpolation numerator and monic quotient are
\[
 F_s F_R=S_2E_bR(1)Q_1+2E_bR(a)Q_a-DR(b)Q_b,\qquad
 U_n=\frac{K_n F_s F_R-2DF_sR}{Q},\qquad Q_x=\frac{Q}{X-x}.
\]
These follow from \(K_n(1)=D\), \(K_n(a)=-DS_2\),
\(K_n(b)=-S_2E_b\), and interpolation at the three old clocks.
The normalizations are shared by both third-clock placements.
Here \(k_n=K_n(a)=-D S_2\), and
\((C_nK_n[y,T]-2H_0Q_T)/k_n=(3S_2D)\rho\) is an exact
polynomial quotient. The quartic is scaled by \((3S_2D)^2\).
In the third comparison use \(A_i,B_i\) scaled by
\(4DH_0F_s\), \(\overline W\) by \(2D(3S_2D)\), and
\(\overline D\) by \(2D(3S_2D)^2\), so the two monomials
have the same scale. The resulting quintic has a common exact
factor \((a-1)^2D^2S_2^2\), already nonzero in the chart.
After these operations the quartic coefficients have
\(a\)-degree at most 14; the quintic coefficients have degree at
most 20 per monomial terminal model, hence at most 22 after
inserting \(R_a\). The padded \((4,5)\) Sylvester determinant
has degree at most \(5\cdot14+4\cdot22=158\), with separated
leading coefficient. It is a necessary projection at all
actual solutions, even at a lifted drop in degree.

The following factors are removed **exactly**, not inferred
from small intervals around forbidden abscissae. For each
guard \(t\) in the table change the first variable to
\(y=(p+t^h Y)/q\). Here \(p=-C_{n,0},q=C_{n,1}\) at the
three old poles, and \(p=q=1\) for \(t=4a^2-7a+1\).
The replay proves the displayed lower bounds on the
coefficient valuations in ascending \(Y\) powers, after
multiplying the transformed quartic and quintic by \(q^4,q^5\).

| \(t\) | \(h\) | Quartic valuations | Quintic valuations | Resultant valuation at least |
| --- | ---: | --- | --- | ---: |
| \(a-1\) | 3 | \(6,6,6,9,12\) | \(9,9,9,9,12,15\) | 18 |
| \(a-2\) | 2 | \(4,4,4,6,8\) | \(6,6,6,6,8,10\) | 12 |
| \(a-3\) | 1 | \(4,3,2,3,4\) | \(5,4,3,3,4,5\) | 10 |
| \(4a^2-7a+1\) | 1 | \(2,2,2,3,4\) | \(2,2,2,3,4,5\) | 4 |

The proof of the last column uses the minimum sum over Sylvester
transversals. Changing variables multiplies the resultant by
\(q^{20}t^{20h}\), with \(q\) a unit at the indicated factor.
Subtract \(20h\) from the minimum sum. The exact coefficient
divisibilities are checked before enclosing any head data;
in particular no approximate multiplicity, sign near a pole or
numerical leading-degree trimming is used.

The deflated degree-110 polynomial has a complete signed Bernstein
cover of 61 real \(a\)-boxes. The linear poles are forbidden, but
the two roots of \(4a^2-7a+1\) need separate checks:
\(C(1)=0\) there since \(C_n(1)=(a-3)S_2(4a^2-7a+1)\).
Then \(f(1)=\rho(1)=0\), so all three \(L_j\) have the exact
factor \(y-1\). Since a genuine \(y\) is non-old, use the
reduced quartic \(F/(y-1)^2\) at those two \(a\)-fibres.
Both reductions have degree two and both real covers contain
two first-clock boxes. This keeps all admissible nearby
first clocks and discards only the exact forbidden \(y=1\)
on the two special fibres.

There are 237 first-clock boxes across the 61 ordinary boxes
and the two special fibres. The paid quintic separates on
172. In each of the remaining 65, reconstruct \(z\) by the
support graph (11b), or by the paid affine third-row equation
when its slope separates. Every such lifted box fails at least
one of the two genuine early cardinal comparisons or one of
the two paid third-row comparisons. There are no remaining
pole, degree, denominator or unresolved graph boxes.

The [full-role replay](sdirk16-affine-mask-side-role-replay.py)
uses the existing sealed-head/model and padded Sylvester
implementations. It constructs one old-parameter projection
for this role and checks its entire real lift cover. The degree
and valuation calculations are for this role, while the
quartic and the simplified paid coordinates above are not
specialized to its chronological placement.

### The other side-terminal chronology has no real frame

Retain the exact physical fixed-head, regular affine, nonzero grouped
defect mean, no length-three pure mean kernel, true weighted adjoint,
feed, share and distinctness hypotheses of the preceding result. In
particular, \(1,a,b=2a-1\) are distinct, \(\gamma K(1)K(a)K(b)\ne0\),
and the complementary intersection \(a=5/3\) is separate. The sole
mask is at \(T=a\); the two starts \(y,z\) and the penultimate \(w\)
are non-old. Suppose now that the actual third live clock is \(b\)
(and hence the fourth is \(1\)). This chronology is also impossible.
Together with the preceding result, this excludes both possible
third-clock placements for this terminal and penultimate type only.
There is no condition on the vanishing of \(V_z\) or the second
strict coefficient, and no inference about another terminal, mask
inventory, or unrestricted stage bound.

Use the same shared reductions for singular \(\mathsf H_T\) and
\(D_*=0\), the same \(F\), and the same reduced paid coordinates
\((\overline W,\overline D)\). In the third receipt (16) take \(i=b\);
the second polynomial is \(B_b\overline W-A_b\overline D\).
All three ingredients come from the same shared rank-one moments,
primitive normalization and actual paid rows. In particular there
is no division by \(V_z\), no new moment bank, and no extra
determinant beyond the single padded \((4,5)\) projection for
this role.

Use the same rational scales as before. At the five monomial
terminal models \(R=X^j\), the interpolation numerator is unchanged;
only the third receipt evaluates its model and primitives at \(b\)
instead of \(1\). The scaled quintic for each of the five models
now has the exact common factor
\((a-1)^2D^2S_2^2E_b\), where
\(E_b=4a^3-24a^2+39a-17\) and \(K_n(b)=-S_2E_b\).
All removed factors are nonzero in the regular chart. After
division each coefficient has \(a\)-degree at most 21 per model,
and at most 23 after inserting the quadratic-in-\(a\) sealed
terminal model \(R_a\). As the unchanged quartic coefficients
have \(a\)-degree at most 14, the padded determinant has degree
at most \(5\cdot14+4\cdot23=162\); its degree-162 coefficient
separates before deflation.

The exact valuations at \(a-1,a-2\) are bounded as previously,
giving factors of multiplicity at least 18 and 12. For the
remaining factors the table gives the new valuations. As above,
recenter at \(p/q\) with \(y=(p+t^hY)/q\), after multiplying
the polynomials by \(q^4,q^5\). Here \(h=1\) in all three rows.

| \(t\) | \(p/q\) | Quartic valuations | Quintic valuations | Resultant valuation at least |
| --- | --- | --- | --- | ---: |
| \(a-3\) | \(-C_{n,0}/C_{n,1}\) | \(4,3,2,3,4\) | \(4,3,3,3,4,5\) | 8 |
| \(G_1=4a^2-7a+1\) | \(1\) | \(2,2,2,3,4\) | \(1,1,2,3,4,5\) | 2 |
| \(G_b=2a^3-14a^2+23a-9\) | \(b\) | \(2,2,2,3,4\) | \(2,2,2,3,4,5\) | 4 |

The coefficients are divided in the rational polynomial ring of
the formal moments and \(a\), uniformly for all five terminal
monomials. The minimum Sylvester transversal valuation less \(20h\)
gives the last column, since \(q\) is a unit at the respective
factor. This proves, before evaluating any sealed head intervals,
the divisibility by
\((a-1)^{18}(a-2)^{12}(a-3)^8G_1^2 G_b^4\).
The reduced projection has degree \(108\).

The forbidden poles \(a=1,2,3\) discard no eligible parameter.
The real zeros of \(G_1,G_b\) must be considered again. They are
exactly the respective \(C(1)=0,C(b)=0\) exceptional fibres after
the old-family guards, since \(C_n(1)=(a-3)S_2G_1\) and
\(C_n(b)=-D G_b\). At either type, with \(\ell\in\{1,b\}\) denoting
the old clock where \(C(\ell)=0\), the identity \(f+CK=\gamma Q\)
and the quotient formula for \(\rho\) give \(f(\ell)=\rho(\ell)=0\).
Thus all three moment polynomials \(L_j\) share the linear factor
\(y-\ell\). The true first clock is non-old, so cover the degree-two
polynomial obtained by dividing \(F\) by \((y-\ell)^2\)
at the appropriate exact parameter roots.
This is an exact specialization, not a deletion of near-old
first clocks.

The complete signed Bernstein covers give 60 ordinary old-parameter
boxes plus two \(G_1\) and three \(G_b\) boxes. Each restored fibre
gives two first-clock boxes. There are 242 first-clock boxes across
all three covers. The paid quintic separates on 176, and the same
two graph reconstructions as in the preceding result fix the
necessary \(z\) in the remaining 66: the support graph in 60,
and the affine paid first-model/third receipt in six. Each then
fails at least one actual early cardinal row or actual third-row
comparison. All leading coefficients and needed lift denominators
separate on their respective boxes.

Use \(\texttt{sdirk16-affine-mask-side-role-replay.py --third-b}\)
for this role, or \(\texttt{--both}\) for both roles with a single
sealed provider preparation. The default still runs and reports
the preceding third-\(1\) proof. The historical zero-response
replay is unchanged.

### Historical zero-response slice

The full third-\(1\) exclusion above supersedes the earlier \(V_z=0\)
proof in the same chronology. Its distinct useful reduction is as
follows. On a true non-old-penultimate frame with \(V_z=0\), the
normalized penultimate factor gives
\[
 K(X)-kH(X)=\kappa(X-T)(X-z),\qquad
 \kappa C(y)(y-z)=\gamma Q_T(y),\qquad
 \kappa\bigl(\Delta_T(XQ)-z\Delta_T(Q)\bigr)=\Delta_T(Q_TK).
\]
Multiplying the first three moments of \(Q_TH\) by
\(k(\Delta_T(XQ)-z\Delta_T(Q))\) gives three affine polynomials
in \(z\). Their \(2\times2\) Hankel determinant has degree at most two;
no division by this scalar is needed. Also the two genuine early
rows and receipt (16) imply \(H_X=T_R=A_i=0\) since
\(\delta=\gamma Q(z)\ne0\).
The active quartic/quintic proof needs none of this extra
zero-response elimination.

The [historical replay](sdirk16-affine-mask-side-second-defect.py)
has unchanged bytes and checks the original 58 old boxes, 116
second lifts and 312 first-lift cuts. The full original derivation
is preserved in the [pinned original note](https://github.com/dzhang314/RKResearch/blob/a64e07e4cc332c54d193a6169a99e3bddbe5bc1c/ai-generated/upper-bounds/real-algebraic/SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md).
The interpolation normalization that both arguments use is
included in the shared proof above.

Run the sibling `sdirk16-affine-masked-terminal-hankel.py` beside
`sdirk16-nonsparse-linked-one-old-penultimate.py`.
The replay shares one refined sealed-head enclosure across the singular
case, the two regular finiteness projections, the vanishing primitive normalization,
the six mesh-fibre exclusions, and the complete check of the joint linear-second-clock
identity locus. No regular roots outside these specified vanishing-normalization, mesh,
or joint-row-identity fibres are enumerated here.

### A terminal mask at 1 with actual third clock \(a\)

Retain the real order-ten fixed-head, regular affine physical chart
used above: actual feed, protected isolation, weighted adjoint,
distinct clocks, nonzero shares, nonzero grouped defect mean, and no paid
length-three pure mean kernel. Use the distinct old clocks
\(1,a,b=2a-1\), with \(\gamma K(1)K(a)K(b)\ne0\); the intersection
\(a=5/3\) remains separate. The sole mask is now at \(T=1\); the
first two clocks \(y,z\) and the penultimate \(w\) are non-old,
and the actual third clock is \(i=a\). This role is impossible.
Neither the vanishing of \(V_z\) nor the value of the second strict
tap is restricted. The role with actual third \(b\), the other
terminal and penultimate cases, and the unrestricted width bound
are not thereby decided.

After the shared singular-\(\mathsf H_T\) and \(D_*=0\) cuts,
use the same rank-one quartic \(F\) and simplified paid quintic
\(B_i\overline W-A_i\overline D\) of the side-terminal proof.
Only \(T=1\) and \(i=a\) are substituted. Here \(k=K(1)=1/2\)
and \(R_T=R_1\) is independent of \(a\). The polynomial normalization
of \(\rho\), with \(c_s=3S_2D\), is
\[
 c_s\rho(Y)=\frac{C_n(Y)K_n[Y,1]-2H_0Q_T(Y)}{D}.
\]
This is exact as a polynomial: \(K_n(1)=D\) and
\(c_s(J-I)K_n+C_nK_n=2H_0Q\) rewrite the numerator as
\(-D(3S_2(J-I)K_n(Y)+C_n(Y))/(Y-1)\), whose inner quotient
is exact by its value at \(1\). In the five monomial terminal
models the scaled quintic still divides by the guarded
\((a-1)^2D^2S_2^2\); there is no new division by a clock difference
or a tap. The scaled quartic and reduced quintic coefficients
have respective \(a\)-degree at most \(18\) and \(27\).
Thus the one padded \((4,5)\) projection has degree at most
\(5\cdot18+4\cdot27=198\), and its leading coefficient separates
at degree \(198\).

For exact projection deflation use the same Sylvester valuation
argument as for the side-terminal proof. Change the first clock
to \(y=(p+t^hY)/q\) and multiply the two rows by \(q^4,q^5\).
At \(t=a-1,a-2,a-3\) use \(p=-[X^0]C_n,\ q=[X]C_n\);
\(q\) is a unit there. At the other two factors use \(q=1\)
and the indicated old center. The coefficient valuations hold
in the rational polynomial ring of the formal sealed moments,
uniformly for the five terminal-model monomials.

| \(t\) | \(h\) | Recenter if \(q=1\) | Quartic valuations | Quintic valuations | Resultant valuation at least |
| --- | ---: | --- | --- | --- | ---: |
| \(a-1\) | 3 | | \(6,6,6,9,12\) | \(9,9,9,9,12,15\) | 18 |
| \(a-2\) | 2 | | \(6,5,4,6,8\) | \(8,7,6,6,8,10\) | 16 |
| \(a-3\) | 1 | | \(2,2,2,3,4\) | \(3,3,3,3,4,5\) | 6 |
| \(G_a\) | 1 | \(a\) | \(2,2,2,3,4\) | \(2,2,2,3,4,5\) | 4 |
| \(G_b\) | 1 | \(b\) | \(2,2,2,3,4\) | \(1,1,2,3,4,5\) | 2 |

Here \(G_a=a^5-14a^4+60a^3-90a^2+45a-6\) and
\(G_b=2a^3-14a^2+23a-9\). Subtract \(20h\) from the
minimum Sylvester transversal valuation as before. The exact
division by the factors in the table leaves degree \(132\).
Restore all five real boxes of \(G_a\) and all three of \(G_b\):
\(C_n(a)=(2-a)G_a\) and \(C_n(b)=-D G_b\). At either exceptional
old clock \(\ell\in\{a,b\}\) the identity \(f+CK=\gamma Q\)
and the divided difference formula for \(\rho\) give
\(C(\ell)=f(\ell)=\rho(\ell)=0\). The three moment polynomials
\(L_j\) have the exact factor \(y-\ell\), so the true non-old
first clock satisfies \(F/(y-\ell)^2=0\) on these specializations.
All eight reduced polynomials have degree two and retain two
first-clock boxes each. No \(C(1)=0\) parameter is discarded by
this deflation.

For the real cover of the degree-\(132\) projection, contract the
**same** certified sealed head to a radius \(2^{-1700}\) box, with
2304-bit directed arithmetic. Its smaller box and uniqueness are
checked by the same contraction test, not by an estimated loss of
digits. For each exact deflation the factor has nonzero constant and
leading coefficients; intersect the forward and reverse directed
polynomial quotient enclosures coefficientwise. They enclose the same
exact quotient, so neither refinement discards a root. The existing
side-terminal replay modes retain their original arithmetic.

The complete covers have 61 ordinary old-parameter boxes plus
the five \(C(a)=0\) and three \(C(b)=0\) fibres. There are 247
first-clock boxes: 182 fail the paid quintic with margin
\(>2^{-30}\). Of the remaining 65, reconstruct the necessary
second clock in 58 by the support graph (11b) and in seven by the
affine paid first-model/third-row comparison (17), in each case
with a separated denominator. Each of those lifts fails a genuine
early cardinal or third-row comparison with margin \(>2^5\).
There are no unseparated pole, degree, or graph boxes.

Run the shared companion
\(\texttt{sdirk16-affine-mask-side-role-replay.py --terminal-one-third-a}\).
It adds one old-parameter projection, with the original shared
moment and row machinery, and leaves both earlier \(T=a\) modes
and the historical zero-response script unchanged.

### The other third clock for a sole mask at 1

Keep the preceding regular affine fixed-head physical hypotheses and
\(T=1\), with exactly the terminal masked. The starts \(y,z\) and
the penultimate \(w\) are non-old, the old defects and \(\gamma\)
are nonzero, and \(a=5/3\) is separate. If the actual third clock
is \(b=2a-1\), the fourth is \(a\) and this role is impossible
as well. Thus both possible third clocks are ruled out for
this terminal and penultimate type. There is no assumption on
\(V_z\) or on the second strict coefficient, and no other mask
or unrestricted stage bound is decided.

Use the same quartic \(F\), support graph, and paid quintic
\(B_i\overline W-A_i\overline D\), now with \(i=b\).
As in the preceding proof \(R_T=R_1\) is fixed in \(a\).
The additional factor \(E_b\) of the scaled quintic has a direct
interpretation. Modulo \(E_b\), the common interpolation numerator
for a model \(P\) retains only \(-D P(b)Q_b\). Since \(K_n(b)=0\)
in this quotient, the normalized correction numerator \(B_n(P)\)
also depends on \(P\) only through the scalar \(P(b)\).

In more detail, write \(p_n=4E_b p_X\) and
\(s_0=D H_0(a-1)^2S_2\). The shared scaled \(p_X\) identity gives
\(s_0 p_n=B_n(J(XK_n))\) modulo \(E_b\). Also
\(((J-I)K_n)(b)=-E_bG_b/3\) by \(C_n(b)=-DG_b\), so
modulo \(E_b\) the two differences in the third receipt are
\(((J-I)(XK_n))(b)=(J(XK_n))(b)\) and
\(((J-I)^2K_n)(b)=-(J(XK_n))(b)\).
The two scaled receipt entries therefore cancel separately:
their terms using \(B_n(P)J(XK_n)(b)\) and
\(P(b)B_n(J(XK_n))\) agree. This is only a polynomial specialization
used to divide out a guarded factor; it does not import a theorem
from the separate zero-old-defect chart.

The replay checks the full common factor
\((a-1)^2D^2S_2^2 E_b\) exactly in the quintic coefficients.
The \(a\)-degree bound consequently becomes \(24\) for the
quintic while remaining \(18\) for the unchanged quartic. The
padded Sylvester determinant has degree at most \(5\cdot18+
4\cdot24=186\), with separated degree-\(186\) coefficient.
Use the same first-clock centers and the same quartic coefficient
valuations as in the preceding proof. The quintic valuations
and the resulting determinant valuations are as follows.

| Factor | Quintic coefficient valuations, in ascending first-clock powers | Resultant valuation at least |
| --- | --- | ---: |
| \(a-1\) | \(9,9,9,9,12,15\) | 18 |
| \(a-2\) | \(7,6,6,6,8,10\) | 14 |
| \(a-3\) | \(3,3,3,3,4,5\) | 6 |
| \(G_a\) | \(1,1,2,3,4,5\) | 2 |
| \(G_b\) | \(2,2,2,3,4,5\) | 4 |

These are coefficientwise exact divisibilities in the rational
polynomial ring of the formal moments and terminal-model basis.
The same minimum-transversal argument, less \(20h\) at each
recentered factor, now leaves a degree-\(126\) projection.
The two specializations are still precisely the real roots of
\(G_a\) and \(G_b\) after the old guards. Restore them separately
and divide \(F\) by \((y-\ell)^2\) only in the actual \(C(\ell)=0\)
family. The ordinary projection cover always lifts the undivided
quartic, even if a numerical old box touches a special enclosure.
The replay also separates the other \(C\)-factor on every restored
box.

The same deep certified sealed head and forward/reverse directed
quotient intersection enclose the exact projection. The complete covers have 53 ordinary old-parameter boxes plus the
five \(C(a)=0\) and three \(C(b)=0\) fibres. No ordinary box
overlaps either exact \(C\)-root family, and each restored
specialization supplies two first-clock boxes. In total there
are 217 first-clock boxes. The quintic separates on 160 by
more than \(2^{-26}\). The support graph determines the second
clock on 50 of the remaining boxes, and the actual affine
first-model/third-row comparison determines it on seven, always
using a separated divisor. Each of those 57 ordered lifts
fails a genuine early cardinal row or paid third-row comparison
by more than \(2^4\). No pole, degree or graph box is left.

Together with the two known \(T=a\) roles, the only remaining old
terminal under these exact regular affine sole-mask, two-new-starts
and non-old-penultimate hypotheses is \(T=b\).

Run the shared companion
\(\texttt{sdirk16-affine-mask-side-role-replay.py --terminal-one-third-b}\).
The other three role modes and the historical zero-response
replay remain unchanged.

### Sole mask at \(b\) with actual third clock \(1\)

Keep the same regular real order-ten affine physical fixed-head
chart, with distinct old labels \(1,a,b=2a-1\), nonzero old
defects and \(\gamma\), and \(a\ne5/3\). The sole mask is at
\(T=b\), the first two live clocks \(y,z\) and the penultimate
\(w\) are non-old, and the actual third live clock is \(1\).
This role is impossible. There is no condition on the second
strict tap or on the vanishing of \(V_z\). The other third
placement \(a\) and unrestricted width remain separate.

#### Normalize the same two projections

Use the same rank-one quartic and paid third-row quintic after
the shared singular-\(\mathsf H_T\) and \(D_*=0\) cuts. Only
their polynomial scales in the old parameter change. Put
\(e=E_b\), \(c_s=3S_2D\), and use
\[
 C_* = eC_n,\qquad
 \rho_* = e c_s\rho
    =\frac{C_n K_n[Y,b]-2H_0Q_T}{-S_2}
    =\frac{3D(J-I)K_n-eC_n}{Y-b}.
\]
Here \(K_n(b)=-S_2e\). These are exact polynomial quotients,
since \(((J-I)K_n)(b)=-eG_b/3\) and \(C_n(b)=-DG_b\).
Use \(C_*,\rho_*\) in the moment row and scales \(2Dc_se\)
and \(2Dc_s^2e\) in the two reduced paid coordinates,
respectively. The second scale follows by cancelling one
explicit \(e\) in the \(2D(c_s e)^2\)-scaled numerator.
Thus the same paid comparison is computed with no new chart
denominator. The quintic coefficients still divide exactly
by \((a-1)^2D^2S_2^2\). The old degrees are at most \(20\)
in the quartic and \(23\) per monomial terminal model in the
quintic, hence \(25\) after inserting the quadratic-in-\(a\)
model \(R_b\). The padded \((4,5)\) projection has degree at
most \(200\), with separated degree-\(200\) coefficient.

#### An exact \(E_b^8\) factor

There is a structural factor beyond recentering at an old
clock. In the formal polynomial coefficients let
\(\mathfrak I=(e,\rho_*)\). The scaled \(L_j\) all lie in
\(\mathfrak I\), so \(F\in\mathfrak I^2\). The scaled
\(M_z,N_z,U,S,G\) and \(E_*\) also lie in \(\mathfrak I\).
The two reduced paid numerators therefore lie in
\(\mathfrak I\): after the explicit \(e\)-cancellation in the
second, the coefficients of these terms are the original
\(C_n,2H_0\) and \(k_n/e=-S_2\).
The two scaled receipt entries also lie in \(\mathfrak I\).
Modulo \(e\), the interpolation and primitive numerators of
a model \(P\) reduce to \(-D P(b)Q_T\) and
\(-D P(b)K_n/(Y-b)\). The same old identity
\(c_s(J-I)K_n+C_nK_n=2H_0Q\) then gives
\[
                 B_n(P)\equiv D S_2P(b)\rho_* \pmod e .
\]
Set \(s_0=D H_0(a-1)^2S_2,\ p_n=4e p_X\). The common
\(p_X\) normalization gives
\(s_0p_n\equiv B_n(J(YK_n))\pmod e\), so
\(s_0p_n\), \(s_0(4e-p_n)\), and \(B_n(R)\) all lie in
\(\mathfrak I\). This proves the same for both scaled
receipt entries, for either actual old third. Hence
\(P_5\in\mathfrak I^2\) locally at every factor of \(e\),
also after its guarded coefficient deflation.

At each prime factor of \(e\), the leading coefficient \(D K_{n,2}\)
of \(\rho_*\) is a unit, so dividing by it gives a monic quadratic
\(W\) with \((e,W)=\mathfrak I\) in that local ring. Apply the
[local factor lemma](#exact-local-factors-and-restored-old-fibres)
with \(s=m=n=2\) and padded degrees \(4,5\).
It gives \(e^8\) in the resultant at each such prime, so the
\(E_b^8\) division is exact before enclosing the head. No leading
unit for the quartic or distinct roots of \(\rho_*\) are needed.
The factor \(e\) is a true old-family guard, not a restored
\(C\)-fibre.

#### Recenter and lift the real cover

Use the following exact Sylvester valuation bounds in the
formal coefficients. For the first three rows recenter at
\(-C_{n,0}/C_{n,1}\), and in the last two at the indicated
old clock. As above the transformed rows are multiplied by
\(q^4,q^5\), and subtract \(20h\) from the minimum transversal
valuation.

| Factor | \(h\) | Old center when \(q=1\) | Quartic valuations | Quintic valuations | Resultant valuation at least |
| --- | ---: | --- | --- | --- | ---: |
| \(a-1\) | 3 | | \(6,6,6,9,12\) | \(9,9,9,9,12,15\) | 18 |
| \(a-2\) | 2 | | \(6,5,4,6,8\) | \(7,6,6,6,8,10\) | 14 |
| \(a-3\) | 1 | | \(4,3,2,3,4\) | \(5,4,3,3,4,5\) | 10 |
| \(G_1=4a^2-7a+1\) | 1 | \(1\) | \(2,2,2,3,4\) | \(2,2,2,3,4,5\) | 4 |
| \(G_a=a^5-14a^4+60a^3-90a^2+45a-6\) | 1 | \(a\) | \(2,2,2,3,4\) | \(1,1,2,3,4,5\) | 2 |

Together with the \(E_b^8\) factor these leave degree \(116\).
The exact zeros of \(G_1,G_a\) are restored as the
\(C(1)=0,C(a)=0\) fibres, respectively. The identity
\(f+CK=\gamma Q\) and the divided difference for \(\rho\)
again give \(C(\ell)=f(\ell)=\rho(\ell)=0\) at the
specialized nonterminal old clock \(\ell\). Thus \(F\) is
divided by \((y-\ell)^2\) **only** on that exact fibre.
Ordinary projected boxes always lift the full quartic.

The same deep sealed-head contraction and bidirectional
exact-factor quotient enclosures give the complete real
cover. The exact remainder of the reduced projection modulo
\(E_b\) has degree at most two. Evaluate its directed
enclosure separately on the three real \(E_b\)-root boxes;
the cubic has one root each in \((1/2,1),(3/2,2),(3,4)\)
by its opposite endpoint signs. The three separated
remainder values certify the coprime quotient and exact
multiplicity eight at each forbidden root. The ordinary
projected rational boxes are checked disjoint from those
three boxes, rather than discarding any near overlap.
The remainder separates by more than \(2^{-6}\) on each
of the three forbidden root boxes, and the complete ordinary
cover is disjoint from them by more than \(2^{-10}\). The
other removed factors are also coprime to \(E_b\).

There are 49 ordinary old-parameter boxes and the two
\(C(1)=0\) and five \(C(a)=0\) boxes. No ordinary box overlaps
either restored \(C\)-factor enclosure. They give 193 first-clock
boxes altogether, including four and ten in the two restored
families. The paid quintic separates on 142 by more than
\(2^{-17}\). Of the remaining 51, the support graph constructs
46 necessary second clocks and the affine first-model/third
comparison constructs five; each uses a separated divisor.
Every one fails at least one actual early cardinal row or
paid third comparison by more than \(2^{-4}\). No pole,
projected degree, or lifted graph box remains unresolved.

Run the shared companion
\(\texttt{sdirk16-affine-mask-side-role-replay.py --terminal-b-third-one}\).
This adds one role, with no change to the four previous modes,
their sealed provider, or the historical zero-response replay.

### Sole mask at \(b\) with actual third clock \(a\)

Keep exactly the preceding real ordinary order-ten fixed-head
hypotheses and regular affine scales. The mask remains solely at
\(T=b\), the starts \(y,z\) and the penultimate \(w\) are non-old,
and now the actual third clock is \(a\) (the fourth is \(1\)).
This chronology is also impossible. The proof allows either value
of the second strict coefficient, and does not assume \(V_z\ne0\).

Keep the same \(T=b\) quartic, the scaled coordinates and the
\(E_b^8\) argument above. In the paid comparison (16) use \(i=a\),
so the quintic is the appropriate scaling of
\(B_a\overline W-A_a\overline D\); no clocks are relabeled in the
old model. No factor other than \((a-1)^2D^2S_2^2\) is removed
from its individual coefficients. Their old degrees are at most
\(27\) for each monomial terminal model and at most \(29\)
after inserting the quadratic-in-\(a\) model \(R_b\).
The quartic old degree bound remains \(20\). The single padded
\((4,5)\) projection has degree at most \(216\), and its degree
\(216\) coefficient separates.

Use the same translates, quartic valuations, and Sylvester
transversal argument as for actual third clock \(1\). The exact
new quintic valuations, uniform in all five monomial terminal
models, are as follows; the \(20h\) term from changing variables
is already subtracted in the final column.

| Factor | Quintic valuations | Resultant valuation at least |
| --- | --- | ---: |
| \(a-1\) | \(9,9,9,9,12,15\) | 18 |
| \(a-2\) | \(8,7,6,6,8,10\) | 16 |
| \(a-3\) | \(4,3,3,3,4,5\) | 8 |
| \(G_1\) | \(1,1,2,3,4,5\) | 2 |
| \(G_a\) | \(2,2,2,3,4,5\) | 4 |

The same local factor lemma applies to this third receipt,
so remove \(E_b^8\) as well. All six removed factors are
pairwise coprime, as checked in the polynomial ring before
enclosing the moments. Their degrees count as
\(42+2\cdot2+4\cdot5+8\cdot3=90\), so the resulting degree
is \(126\).
As above, each of the two \(C(1)=0\) and five \(C(a)=0\)
parameter boxes is restored. Only on the corresponding exact fibre
use \(F/(y-\ell)^2\), for \(\ell=1,a\). Every ordinary box
uses the full quartic. At the three forbidden \(E_b\)-roots,
the exact degree-at-most-two remainder of the reduced
projection separates by more than \(2^{-11}\); all ordinary
boxes are disjoint from those root enclosures by more than
\(2^{-12}\). Thus no near collision is counted as an exact pole.

The complete cover gives 59 ordinary old-parameter boxes, none
overlapping either restored \(C\)-factor enclosure. Including the
four and ten first-clock boxes from the two restored families,
there are 231 first-clock boxes. The paid quintic separates on
169 by more than \(2^{-21}\). Of the other 62, the support
graph (11b) determines 57 candidate second clocks and the affine
first-model/third equation determines five, always with a
separated divisor. Each fails an actual early cardinal or paid
third comparison by more than \(2^{-3}\). No pole, degree drop,
or reconstructed graph box is left undecided.

Run `sdirk16-affine-mask-side-role-replay.py --terminal-b-third-a`.
Together the six roles exhaust the regular affine fixed-head
chart with a sole mask at an old terminal, two non-old starts
and a non-old penultimate. The [old-terminal entrance theorem](SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md)
already requires those two non-old starts under these
fixed-head assumptions. Together with the six old-penultimate roles
above, this excludes either penultimate type in the regular affine
fixed-head chart with a sole mask at an old terminal. Other mask
chronologies, singular old families, and unrestricted width are
outside this conclusion.

## Affine sole terminal mask with zero third old defect

**Result.** Retain the real ordinary order-ten fixed-head causal physical
six-site chart, with nonzero quadratic-defect mean, nonzero second old
defect, no pure mean-kernel generator through length three, and the established
feed, protected isolation, weighted adjoint, distinctness and nonzero-share
hypotheses. Use the affine old labels \(1,a,b=2a-1\), a sole mask at an old
terminal \(T\), and two non-old initial labels \(y,z\). If \(K(b)=0\), this chart
is impossible. All penultimate labels and both zero and nonzero second strict
coefficients are included. This is not a conclusion about regular old defects
or unrestricted stage counts.

Use the existing affine \(K,C,\gamma\) and write
\[
 Q\coloneqq(X-1)(X-a)(X-b),\qquad Q_2\coloneqq(X-1)(X-a),\qquad
 f\coloneqq(J-I)K .
 \tag{1}
\]
Then \(f+CK=\gamma Q\), so \(f(b)=0\) and \(f_2=f/(X-b)\) is a polynomial.
The affine old-family formula for \(K(b)\) shows that the old parameter must
satisfy \(4a^3-24a^2+39a-17=0\). All three real covering boxes have the genuine
old-family divisors and \(\gamma\ne0\). The \(b\) label cannot be a mask because
every \(u_x=\lambda/D_x\) is nonzero, so \(T=1\) or \(a\). Write \(d\) for
the other label among \(1,a\).

### A common physical comparison at the second row

The four-dimensional zero-model space consists of a quadratic multiple
of the defect and one mean-kernel vector. Its old projection has rank three.
Since the defect vanishes at \(b\), that mean-kernel vector has a nonzero
old entry there. An old-null zero-model vector must therefore have zero
kernel coefficient and a quadratic multiplier vanishing at \(1,a\).
It follows that its mean lies on the line spanned by \(uQ_2\); nothing is
divided by \(K(b)\).

On the first row, \(V_y=\gamma Q(y)/C(y)\ne0\) and \(u_y=-f(y)/C(y)\).
The actual paid commutator has first value \(Z_y=-V_y\), so its multiple
of \(uQ_2\) is \(\gamma/f_2(y)\). This denominator is nonzero at an actual
clock because \(u_y\ne0\) and \(y\ne b\). At the second row,
\[
 Z_z=-V_z+(z-y-2)\delta,\qquad
 \delta=((S-I)\mathbf V)_z=f(z)+C(z)u_z .
\]
The first formula follows by applying the actual second row to
\(\mathbf V,S\mathbf V\); it does not assume \(\delta\ne0\).
Equating with the same pure line and using
\(u_z=-f(y)\Omega(z)/(C(y)\Omega(y))\) gives the cleared necessary cut
\[
 \begin{split}
 0={}&f_2(y)\left[-qK(z)-e
       +(z-y-2)(qf(z)-C(z)e)\right]
       +\gamma e Q_2(z),\\
 q&\coloneqq C(y)\Omega(y),\qquad
 e\coloneqq f(y)\Omega(z).
 \end{split}
 \tag{2}
\]
Here \(\Omega\) is the known scalar cardinal polynomial
\(U D_y=\Omega(z)\), \(U D_z=\Omega(y)\),
\(U=\mathcal M(Q(X-y)(X-z))=D_w\), from the six-clock scalar rule.
The cut introduces no interval division by the exceptional defect or
by the strict tap.

### First choose the penultimate model

The normalized penultimate model is \(P_*=R_\tau+\eta V_T\).
Its actual mean is zero at mask \(T\), which forces the coefficient of
the zero-model kernel vector to vanish. Thus the old value at \(b\) of
the model itself is zero: \(P_*(b)=0\). This deduction uses \(K(b)=0\),
not a correction interpolated by division at that label.

If \(\tau=b\), the other unmasked old label \(d\) has zero penultimate
mean, so \(P_*(d)=0\) as well. Therefore
\(V_T(d)R_b(b)-R_b(d)V_T(b)=0\) is necessary.

If \(\tau\ne b\), the penultimate mean is zero also at \(b\), so the
quadratic correction to the model vanishes at \(b\) in mean coordinates.
In the representation \(EP_*-u EF_{P_*}\), this means \(F_{P_*}(b)=0\)
because \(u_b\ne0\); at \(1,a\) use the ordinary interpolation
\(F_{P_*}(i)=P_*(i)/K(i)\). All equations also apply to a homogeneous
rescaling of \(P_*\). When \(\tau=d\), use
\(P=V_T(b)R_d-R_d(b)V_T\), which is that rescaling by \(P_*(b)=0\).
Then \(KF_P-P\) is divisible by \(Q\), and zero first mean gives
\(B_P(y)=0\), where \(B_P=C(KF_P-P)/(\gamma Q)-F_P\).
This is quadratic in \(y\). Given \(y\), the shared first-mask cut remains
quadratic in \(z\):
\[
 [\gamma Q_T(y)-C(y)K[y,T]]\Omega(z)-K(T)C(y)N=0,
 \quad Q_T\coloneqq Q/(X-T),\quad N\coloneqq U\mathcal M(XQ_T(X-z))-W\mathcal M(Q_T(X-z)).
 \tag{3}
\]
Here \(W=Uw\) and \(U(D_T-D_y)=(T-y)N\). Equation (3) follows from
the mask scale \(\lambda=K(T)D_T\) and \(u_y=-f(y)/C(y)\),
after cancellation of the true non-old factor \(y-T\).

### A reusable rank-one quartic when the penultimate is non-old

Suppose \(\tau=w\) is non-old. The model and correction both vanish
on the two old labels other than \(T\) (including \(b\) as above),
so \(P_*=Q_T H\), and \(F_{P_*}=Q_T H(T)/K(T)\).
If \(H(T)=0\), the first two non-old zero means give \(H(y)=H(z)=0\);
then the degree-at-most-two \(H\) vanishes, contradicting the nonzero
actual penultimate mean. Normalize \(H(T)=1\).
The first row and the two exact old factors give \(u_y=K(T)H(y)\), hence
\[
 \rho(X)\coloneqq\frac{-f(X)/K(T)-C(X)}{X-T},\qquad
 H(X)=1+(X-T)\bigl[\rho(y)/C(y)+h_2(X-y)\bigr].
 \tag{4}
\]
The numerator vanishes at \(T\), so \(\rho\) is a quadratic polynomial.
These normalization steps also work for nonzero \(K(b)\) in the same
terminal-mask chart.

Use the paid primitive row
\(\Delta_T(F)=\mathcal M((X-T)(JF-F))\).
It vanishes on \(R_\tau\) and \(V_T\), hence on \(Q_T H\).
Let
\[
 \begin{aligned}
 A_j&\coloneqq\mathcal M(X^jQ_T),\qquad q_j\coloneqq\mathcal M(X^jQ),\\
 a_j&\coloneqq C(y)A_j+\rho(y)q_j,\qquad b_j\coloneqq q_{j+1}-yq_j,\\
 D_*&\coloneqq \Delta_T(XQ)-y\Delta_T(Q),\\
 E_*&\coloneqq C(y)\Delta_T(Q_T)+\rho(y)\Delta_T(Q),\\
 L_j&\coloneqq D_* a_j-E_* b_j,\qquad j=0,1,2.
 \end{aligned}
 \tag{5}
\]
In fact each \(L_j\) is quadratic in \(y\): expand it as
\[
 C(y)[D_*A_j-\Delta_T(Q_T)b_j]
       +\rho(y)[\Delta_T(XQ)q_j-\Delta_T(Q)q_{j+1}],
\]
where the cubic terms have canceled. Since the actual normalized penultimate
mean is supported solely at \(w\), its three model moments in (4) satisfy
\(a_j+C(y)h_2 b_j=\xi w^j\) for the same nonzero \(\xi\).
Also \(C(y)D_* h_2+E_*=0\). Thus \(L_j=D_*\xi w^j\), and in particular
\[
                     L_0L_2-L_1^2=0 .
 \tag{6}
\]
This is a direct quartic projection, with no extra factor from scalar
completion. It does not discard any value by
division in \(D_*\).

If \(L_0=0\) on a physical frame, then \(L_1=0\) as well. On the six
exceptional old-parameter/terminal boxes the replay covers every real root
of \(L_0\) and separates \(L_1\) there, proving that no such frame was lost.
Therefore recover \(w=L_1/L_0\). Scalar precision gives
\[
           z=\frac{L_0 b_2-L_1 b_1}{L_0 b_1-L_1 b_0},
\]
whose denominator is \(L_0 D_z\) on an actual frame, and is checked on
each retained quartic box. These calculations use no strict-tap fit; the
quartic follows from a rank-one moment identity and can be reused
independently of the numerical exclusions below.

### Exact coverage in the zero-old-defect chart

The three exceptional old-parameter boxes and both possible terminals
give six direct old-penultimate determinants (for \(\tau=b\)); these
separate by more than \(3000\). For \(\tau=d\), the twelve first-clock
lifts and then the 24 quadratic second-clock lifts are complete, with
both discriminants checked in every required real quadratic.
For \(\tau=w\), the six quartic real covers give four boxes each.
The \(L_0,L_1\) common-root checks, the two clock-recovery denominators,
and distinctness of \(w\) separate. All 24 old-penultimate and all 24
non-old-penultimate lifts fail (2) by more than \(2^{-13}\).
No update to a global stage bound or claim about regular affine fibres
follows.

Run `sdirk16-affine-masked-terminal-zero-old-defect.py` beside the shared
`sdirk16-nonsparse-linked-one-old-penultimate.py` provider. It reuses the
same exact refined sealed head, directed interval operations and full
real Bernstein covers, with direct directed quadratic formulas where
appropriate.
