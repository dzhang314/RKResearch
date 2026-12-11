# Exact constant-multiplier exclusion in the dense localized cubic chart

**Theorem.** In the real strict nineteen-stage aligned full-spread \((f_5,f_6)=(5,7)\) two-escape single-clock core with dense \(\alpha=\delta=0\), the genuine terminal multiplier \(N_1\) cannot be a nonzero constant. Its zero case was excluded separately. The new proof uses original-tableau equations and direct characteristic-zero polynomial arithmetic; it does not assume any real or algebraic coefficients are integral at a finite place. It does not exclude affine \(N_1\) or change the unrestricted real ERK12 interval **19–20**. This is not native Lean.

## 1. Four necessary original-coordinate equations

Use the [dense head fit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-head-fit-and-nonzero-coupling/README.md) and [compulsory actual pair](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-unshared-first-pair-quadratic/README.md). Constancy and nonzero \(N_1\) imply it is coprime to \(F(X)=XD_5(X)\), so the preceding theorem applies in both reverse inlet alternatives and all permitted \(h\)-statuses. Normalize \(Z=c/t,\ A_0=A/t,\ V=v/v_3,\ W=w/(t^2v_3)\), \(t=c_3\ne0\). Let \(p=2t,\ r=tz,\ z=c_6/t\notin\{0,1,2\}\), and \(y=c_8/t=c_9/t\notin\{0,1,2,z\}\). Let
\[
 \begin{gathered}
 q(Z)=3Z^2-15Z+20,\qquad T(Z)=Z^3 q(Z),\qquad f(Z)=Z^2(2-Z),\\
 k(Z)=Z^2(Z-1)(3Z-7)/3,\qquad
 \mathcal R(Z)=-Z\bigl((z-4)Z^2+6Z-2z\bigr)/(z-2).
 \end{gathered}
\]
The real \(q\) is everywhere positive. On actual active cubic sites \(V=\mathcal R(Z)\). The first middle pair gives the quadratic
\[
              A=(3z^2-4z-8)y^2+(-9z^3+29z^2-28z+20)y
                         +18z^3-66z^2+60z=0 .                   \tag{1}
\]

Write \(m(Z)=v_3M_3(tZ)\) for the actual normalized cubic multiplier. The marker at every relevant stage is \(F(tZ)=Vm(Z)+N_1t^2v_3 W\), since these are nonterminal and \(d\)-silent. At clean5, \(W_5=-4/3\) and
\[
                         N_1t^2v_3=-3F(2t)/4,\qquad F(2t)\ne0 .
\]
At the clean7 echo, \(W_7=-T(z)/12\). Hence
\[
                       E=\frac{16F(tz)-T(z)F(2t)}{tz(z-2)}=0 .   \tag{2}
\]
The division is exact as a polynomial and all removed factors are nonzero at the actual tableau.

The [clean fifth scalar advance](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-shifted-pair-exit/README.md#2-a-true-grade-six-advance-gives-a-cubic-for-the-first-pair), up to the first displayed residual with \(A_*,B_*\), uses only the first actual pair, the exact first seven and the clean sites. It requires no shared root and applies here:
\[
 \frac{y^3A_*}{60}+\frac{W_9 z B_*}{5q(z)}=0,\quad
 A_*=2y^3-3y^2z-9y^2+15yz+10y-20z,\quad
 B_*=2yz-5y-3z^2+11z-10.
\]
In this chart \(W_9=-4F(ty)/(3F(2t))\). The resulting polynomial gate can be divided twice more:
\[
 G_1=\frac{y^3 A_*q(z)F(2t)-16zB_*F(ty)}{ty(y-2)},\qquad
 G=\frac{G_1-(z^3-6z^2+10z)E}{y-z}=0 .                          \tag{3}
\]
The identity \(G_1(t,z,z)=(z^3-6z^2+10z)E\) is exact, and \(y,z\) satisfy the earned pair guards. Unlike the shared-marker quotient, this \(G\) has degree four in \(y\).

For the fourth equation use raw8 itself. The genuine compensated grade-four \(K_2\) from the first-seven calculation vanishes through clean7, so \(A_0K_2=0\) at raw8. Inserting \(V=\mathcal R(y)\) into the two true primitive identities gives its actual fifth read
\[
 W_8=\frac{15(y-z)(y-2)(\mathcal R(y)-f(y))
                  -(3y^2+3y-14)\mathcal R(y)-T(y)}{12}.
\]
The three initial cubic reads give
\[
 m(1)=F(t),\qquad m(2)=-F(2t)/4,\qquad
 m(z)=\bigl(T(z)F(2t)/16+3F(2t)k(z)/4\bigr)/f(z);
\]
the last uses the earned echo (2). By the dense polynomial identity \(F=R_3M_3+N_1S_5\), \(\deg S_5\le5\); since \(N_1\) is constant, \(\mathcal R\) and \(m\) are both exactly cubic. Thus \(z\ne4\), and the leading coefficient of \(m\) is \(-132t^6(z-2)/(z-4)\). Interpolation at \(1,2,z\) plus this leading coefficient determines its entire cubic. The raw8 marker is now
\[
                         F(ty)-\mathcal R(y)m(y)+3F(2t)W_8/4=0 .
\]
Its rational denominator divides \(8(z-4)(z-2)(z-1)\); the exact numerator factors by \(ty(y-1)(y-2)\). Both products are earned nonzero, so its primitive remaining numerator \(H\) also vanishes.

## 2. Exact elimination, including the critical specialization

Take primitive integer forms of \(A,E,G,H\) (only fixed nonzero rational scales are removed). The two \(y\)-resultants have earned factors \(z^2\) and \(z-2\), respectively, so actual \((t,z)\) must satisfy
\[
                 B_G=\operatorname{Res}_y(A,G)/z^2=0,\qquad
                 B_H=\operatorname{Res}_y(A,H)/(z-2)=0 .
\]
Eliminate \(z\) against \(E\) in each. The primitive input degrees in \((t,z,y)\) are \((0,3,2),(5,4,0),(5,6,4),(5,4,2)\). The projected integer polynomials have degrees 125 and 95. Their direct characteristic-zero gcd is proportional to \(t^{12}F'(2t)\), **not** to \(t^{12}D_5(2t)\). No nonzero quadratic or resultant leading coefficient at the actual clocks is assumed: a common finite root makes the corresponding formal Sylvester determinant vanish after every specialization, including degree drops.

Actual \(t\ne0\) thus forces \(F'(2t)=0\). For the chosen primitive normalization the exact identity is \(E(t,2)=4F'(2t)\); hence
\[
                  E_2(t,z)=\frac{E(t,z)-4F'(2t)}{z-2}
\]
is an integer polynomial that vanishes at the actual \((t,z)\), since the true harmonic inlet has \(z\ne2\). The projections of \(E_2\) against the same \(B_G,B_H\) now have degrees 120 and 95 and each has constant exact gcd with \(F'(2t)\). Thus the apparent critical specialization contributes no actual root off the forbidden echo label. This excludes every nonzero constant \(N_1\) in the stated chart.

## Replay

Exact rational reconstruction and integer polynomial resultants and gcds, using SymPy and python-flint. A cold run took 1.115 s in the research environment.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
