# All scalar quadratics honest, one scalar cubic and two scalar quartics force an early contradiction

This excludes a local physical ingress of the two-old-Euler
twelve-scalar splice. It does not assume or test any fifth
equation. The scalar quadratic defect vanishes at every real
scalar site, yet the genuine earlier raw Euler still has its
nonzero quadratic defect. The true scalar cubic cofactor
space is one-dimensional and the true scalar quartic space
is two-dimensional. These hypotheses are materially different
from the affine nonzero quadratic model of the
[three-direction quartic control](../erk12-f8-twelve-scalar-rankthree-ten).
The statement is scoped and does not change a general bound.

## Actual local vectors and first two scalar rows

Use the local reverse clock \(Y=T/a\) and a true earlier
old Euler at \(Y=1\), which receives only the old origin.
Write \(d=\mathcal L Y-Y^2/2\). It is zero at every
scalar site and the origin, and equals \(-1/2\)
on the raw nonorigin old pair. Thus \(d\) is a real
pure old defect and \(H=\mathcal Ld\) is a genuine
cubic. The actual scalar endpoint columns are silent.
The first three actual scalar clocks \(s,u,t\) are
distinct and nonzero, distinct from the special last
scalar clock one. The nonzero actual bare ratios are
used only to express scalar cofactor ranks; no sign
restriction is used.

On each scalar, \(H_i=-\alpha_i/2\), where
\(\alpha_i\) is its actual earlier nonorigin old tap
(or total tap on those two identical raw old inputs).
At \(s\), the only nonzero-clock earlier donor
is the old Euler. The true quadratic honesty
\(\mathcal LY(s)=s^2/2\) gives
\(\alpha_s=s^2/2\) and \(H_s=-s^2/4\ne0\).
The only scalar cubic cofactor direction is therefore
the one of \(H\). Evaluating the actual pure cubic
deviation at \(s\) fixes
\[
             \mathcal LY^2-Y^3/3=\xi H
             \quad\hbox{on scalars},\qquad
             \xi=-2+4s/3 .
\]
The earlier old Euler value of this deviation is
not substituted from the scalar formula.

At \(u\) the true old and \(s\) taps satisfy their
first two pure value equations and
\(\alpha_u=-2H_u\). Solving them gives
\[
        H_u=u^2(2u-3s)/(4s),\qquad
        \beta_u=u^2(u-s)/s^2 ,
\]
where \(\beta_u\) is its actual tap at \(s\).
Hence the genuine earlier cubic input \(H\) has
primitive value \(\mathcal LH(u)=\beta_u H_s
=-u^2(u-s)/4\), because the raw old Euler
has \(H=0\). This is nonzero.

The scalar rank-two quartic space is precisely the
span of the scalar cofactor of \(H\) and its actual
clock multiple \(YH\): they are independent at the
actual distinct labels under the indicated rank
hypotheses in the twelve-scalar chart (the true
cubic cofactor polynomial for \(H\) has degree at
most two, so it is live at at least eight of the
ten distinct scalar sites). Therefore the scalar
values of both actual quartic deviations
\[
       \mathcal LH=H\,\ell(Y),\qquad
       \mathcal LY^3-Y^4/4=H\,f(Y)
\]
use affine \(\ell,f\).
If \(H_u=0\), the first expression would require
\(\mathcal LH(u)=0\), contradiction. This closes
the very real \(u=3s/2\) case before any quotient.
Thus the two polynomials are fixed by the first
two actual scalar rows:
\[
 \ell(Y)=-\frac{s(Y-s)}{2u-3s},\qquad
 f(s)=s^2-2,\qquad
 f(u)=\frac{-2H_u+u^2s(u-s)-u^4/4}{H_u}.
\]

## Undivided third-row gate

Write \(h=H_t\), with no nonzero requirement on \(h\).
The actual earlier old tap is \(-2h\).
The actual taps \(b,c\) at \(s,u\) must solve
\[
  sb+uc=t^2/2+2h,\qquad
  s^2b+u^2c=t^3/3+(4s/3)h .
\]
Their determinant is \(su(u-s)\ne0\).
Use these two original reads to eliminate \(b,c\)
from the two true quartic equations
\[
         H_sb+H_uc=h\ell(t),\qquad
       -2h+s^3b+u^3c=t^4/4+h f(t).
\]
The replay reconstructs both residuals directly.
Multiplying by the live denominators gives the
two affine numerators \(C_0=C_{0,h}h+C_{0,0}\)
and \(C_1=C_{1,h}h+C_{1,0}\):
\[
\begin{split}
 C_{0,h}&=-4s(3st+su-2u^2),\\
 C_{0,0}&=-t^2(3s-2u)(st+3su-2tu),\\
 C_{1,h}&=4s(3st-5su-3tu+4u^2),\\
 C_{1,0}&=t^2(3s-2u)(4st-6su-3t^2+4tu).
\end{split}
\]
The original residual denominators before clearing
are \(12s(3s-2u)\) and \(12(3s-2u)\).
No individual coefficient \(C_{j,h}\) or \(h\) is
divided. The undivided cross identity is
\[
     C_{0,h}C_{1,0}-C_{1,h}C_{0,0}
           =-36\,s^2 t^2(s-t)(3s-2u)(t-u)^2 .
\]
It is nonzero by the actual nonzero and distinct
clock guards and the separately excluded \(H_u=0\).
Thus the original two affine equations cannot share
any \(h\), even a locally honest \(H_t=0\).
The true third scalar is impossible in this chart.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and SymPy. The symbolic replay checks both
original numerators, the undivided cross in two forms,
and the nonzero honest-second quartic.
