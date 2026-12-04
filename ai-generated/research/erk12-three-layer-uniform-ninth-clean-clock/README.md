# The ninth stage repeats the eighth clock, and only a one-parameter clean inlet remains

Under the hypotheses of the [uniform first-eight theorem](../erk12-three-layer-uniform-first-eight/README.md),
physical 9 is **clean**, with the same numerical clock as dirty 8.
No exception is needed for a varying dirty peer, a varying clean origin,
a singular marker, the corrected-silent case, or a numerical zero among
the earlier dirty clocks. In the normalization by \(t=c_5\ne0\), the
three distinct nonzero clean clocks at 5, 7 and 9 are \(1,r,s\), with
\[
 \begin{split}
 0=P(r,s)\coloneqq {}&(6r^2-4r-4)s^2\\
 &+(-18r^3+29r^2-14r+5)s+18r^3-33r^2+15r.                         \tag{1}
 \end{split}
\]
In particular \(r\ne0,1,1/2,\ s\ne0,1,r\). For a fixed \(r\), there
are at most two \(s\)'s. The normalized true head at 9 is uniquely
determined by \(r,s\). In the late-surplus two/three case the actual
terminal marker then permits at most **five** physical scales \(t\) per
candidate pair. These counts concern clock triples, not tableaux.
No uniform width-19 impossibility is asserted.

## Three actual inputs vanishing on all eight physical predecessor rows

Use the preceding proof's normalization \(D=(4-2r)X^2-3X+r\), its
numerical defect \(d\) with the same scaling, and \(H_2=(X-a)(X-b)\),
\(H=X(X-1)(X-r)\). Let \(M=X^3(6X^2-15X+10)\), \(R=M(r)\ne0\).
We first choose a genuine grade-five representative \(\omega\) of the
forward head, avoiding special raw values in the denominator.
The preceding proof gives
\(X^2(X-1)-D L_1=\lambda H_2(X)(X-r)\). Multiply by \(30(X-1)\):
\[
 \zeta\coloneqq M'(c)-30d(C-I)L_1(C),\qquad
                 \omega\coloneqq M(c)-A\zeta.                       \tag{2}
\]
Here \(M'=30X^2(X-1)^2\). The numerical vector \(\zeta\) vanishes
through 6, including the earlier dirty and clean peers separately.
Thus \(\omega=M(c)\) through 7, with \(\omega_5=1,\omega_7=R\);
at 8 its value is \(M(s)-A_{87}M'(r)\). In particular \(\omega\)
is a nonzero quotient head and may replace any earlier representative.

Put \(\Phi=X(X-1/2)-\mu D=\rho H_2\), where
\(\rho=r/(2kr-4k+r)\), \(\mu=-\rho k/r\), \(k=ab\).
These equalities follow from the first-eight relation for \(a+b\);
the denominator is nonzero there. Direct division in (2)'s
preceding polynomial identity gives \(\lambda=\rho/(r-1)\)
also when \(r=2\) (linear \(D\)). The first-eight kernel with genuine
scalar primitive proportional to \(X^2(X-1)^2(X-r)\) had sole
nonzero predecessor input at 7. Its true primitive on dirty 8
therefore gives the literal tap
\[
   A_{87}=\lambda (s-r)H_2(s)(s-1)(s-r)/[r^2(r-1)^2].             \tag{3}
\]
None of the five genuine dirty amplitudes is cancelled.

Here are the three scalar-model and head-coefficient pairs:
\[
 (P_A,0)=(HD,0),\quad
 (P_B,0)=(H(X-1/2)(X-s),0),\quad
 (P_C,1)=(-M+\kappa H(X-1/2),1),\qquad
                 \kappa=30(s-r)/(r-1).                            \tag{4}
\]
For the first input subtract \(dH\); it vanishes on every dirty row.
For the second subtract \(\mu d(C-I)(C-rI)(C-sI)\).
At dirties \(a,b\) this clears the two actual values by \(\Phi=0\);
the other three dirty clocks are already zeros of the displayed factors.
Both inputs vanish on every clean at \(0,1,r\). For the last use
\(P_C(c)+\omega-\kappa\mu d(C-I)(C-rI)\). It vanishes through
7 by (2) and the same \(\Phi\)-identity. At 8 its residual value is
\(-A_{87}M'(r)+\kappa(s-1)(s-r)\Phi(s)=0\) by (3).
All corrections have true grade at most five. No singleton assumption
on any later coordinates is involved.

Write \(J_i=JP_i,\ Jf(X)=\int_0^X f\). Define affine \(L_i\) by
\(L_i(1)=J_i(1),\ L_i(r)=J_i(r)/R\) for \(i=A,B,C\). The genuine
advance of input \(i\) is \(J_i(c)+d V_i(C)-\omega L_i(c)\) for
a polynomial \(V_i\) of degree at most four: its discrepancy belongs
to the actual \(F_6=U+\omega\mathcal P_1\), and its zero reads on
clean 5 and 7 calibrate \(L_i\). These advances still vanish at 9.

## A varying peer is impossible

First \(r=1/2\) is impossible, independently of \(s\). In that case
\(D=H'\) and \(J_A=H^2/2\), so \(L_A=0\). The first input in (4)
is zero on *all* dirty stages and every clean at \(0,1,1/2\).
At the first later clean with a different nonzero clock \(y\), its
true advance would be zero by strictness, yet has clean reading
\(H(y)^2/2\ne0\). Such a third clean clock exists by the original
third-clean cut (or by the late-surplus clean count).

For the remaining \(r\) the first two affine functions \(L_A,L_B\)
have independent endpoint evaluations at \(1,r\): the numerator
of their determinant, up to a nonzero constant, is
\((r-1)^3(r-s)(2r-1)\); the only nonconstant denominator is a
power of \(6r^2-15r+10>0\). They cannot vanish together at any
scalar \(y\). At any retained old clock/status pair the difference
between the three zero primitive readings at 9 and at the old
matching row is \(-(\omega_9-\omega_{\rm old})L_i(y)\). Hence no
different head value at such a pair is possible. An equal head
would give identical incoming rows by the full eight-dimensional
fourth-grade prefix rank already established. Position 9 is therefore
a new nonzero clean clock \(y\ne1,r\).

## Its two coordinates are determined by a quadratic and an affine system

At this new clean the three conditions are
\(J_i(y)=W L_i(y)\), where \(W=\omega_9\). At least one of
\(L_A(y),L_B(y)\) is nonzero, so \(W\) is unique.
For clarity in the exact elimination let
\(U_y=y^2(y-1)(y-r)\), \(Q_0=6r^2-15r+10\), and form the three
determinants \(\Delta_{ij}=J_i(y)L_j(y)-J_j(y)L_i(y)\).
Their scalar multiples
\[
 a=720Q_0\Delta_{AB}/U_y,\quad
 b=-24(r-1)Q_0\Delta_{AC}/U_y,\quad
 c=-48(r-1)Q_0\Delta_{BC}/U_y
\]
are actual polynomials affine in \(s\); \(U_y\ne0\). Expanding (4)
and integrating gives
\[
 \begin{aligned}
 b-a&=-4(y-r)(r-1)P(r,y),\\
 a|_{s=y}=c|_{s=y}&=-(y-r)P(r,y),\\
 \operatorname{Res}_y(\partial_s a,\partial_s c)
       &=-576r(r-1)^6 Q_0^3\ne0 .
 \end{aligned}                                                      \tag{5}
\]
Thus \(P(r,y)=0\), and if \(s\ne y\) the affine identities force
both derivatives in (5) to vanish at this very \(y\), impossible.
This proves \(y=s\) and (1). No leading coefficient was divided out.
For \(r\ne0,1\) the polynomial (1) could vanish identically in \(s\)
only at \(r=5/6\) by its constant coefficient; its quadratic
coefficient is nonzero there.

Finally assume the original terminal marker \(F(c)=e_{19}+u_0+
\omega Q(c)\), \(F=X(132X^5-330X^4+300X^3-120X^2+20X-1)\),
with \(Q\) the actual affine multiplier for this representative.
At clean 5,7 it gives \(Q(t)=F(t)\) and \(Q(tr)=F(tr)/R\).
At clean 9 the exact necessary scale equation is
\[
 (r-1)F(ts)=W[(r-s)F(t)+(s-1)F(tr)/R].                            \tag{6}
\]
It does not divide by any marker value or by \(W\). Both sides have
a factor \(t\). After division the resulting polynomial has degree at
most five and is not identically zero: the evaluation columns of
monomials of degrees 1,2,3 at the three nonzero distinct labels
\(1,r,s\) are independent, their coefficients in \(F\) all nonzero,
and the coefficient of \(F(ts)\) is \(r-1\ne0\).

The replay checks all finite polynomial identities over the rationals.
This is a mathematical chart result, not a native Lean stage bound.
