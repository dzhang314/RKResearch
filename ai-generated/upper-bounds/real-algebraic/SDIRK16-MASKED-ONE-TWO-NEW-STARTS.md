# Complementary SDIRK10: masked terminal 1 and two non-old first labels

**Scope.** Keep the real ordinary order-ten fixed-head causal
physical six-site chart, nonzero \(M\mathbf g\), no pure
length-three mean-kernel generator, and all feed, isolation,
adjoint, and nondegeneracy hypotheses of the preceding
companions. Use the complementary old family
\(b=4-a,t=0\). The terminal is the masked old label \(1\);
the first two live labels \(y,z\) and the penultimate
\(\tau\) are non-old. This chart is impossible. Other
masked terminals, old penultimate slots, and zero masks
are not included in this first part. The affine zero-scale exclusion is separate, and the final section handles the old penultimate for the same masked terminal.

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
