# Actual rough fifth-row deformation: quartic rank penalty and repeated-clock gauges

This is an exact old-bank calculation in the real
`F8/R5/S8−1` construction, not an ordinary order-12 construction or a
no-go for every five-row reverse bank. It keeps the first four old rows
of [the moving-Jacobi splice](../erk12-twenty-r5-moving-jacobi-depth-four)
and changes the fifth original row.

## Original rows and quadratic frame

The original first three strict stages have clocks \(0,a,b\), with the
third row \((b-u,u)\). Let \(\beta\) be the integrals through \(\rho\)
of the three quadratic cardinals at these clocks. Set
\(u=\rho^3/(6a\beta_b)\) and use \(\beta\) itself as the original fourth
row. For the physical reverse operator \(L\), diagonal clock \(C\), and
clock vector \(c\), write
\[
 d=Lc-c^2/2,\qquad f=Ld,\qquad e=Lc^2-c^3/3 .
\]
On these four rows the exact identities are
\[
 Cd=a d+\gamma f,\qquad
 e=(2a/3)d+\xi f,\qquad
 \gamma=-\frac{3b-2\rho}{\rho},\qquad
 \xi=-\frac{2(3ab+a\rho-2b\rho)}{3a\rho}.
\]
Require the nonzero and distinct clocks in this frame, \(\beta_b\ne0\)
and \(\gamma\ne0\). For a fifth clock \(r\) and actual defect
\(d_r=z\), its four original taps are obtained by imposing, on
\(\mathbf 1,c,c^2,d\), respectively,
\[
       r,\quad r^2/2+z,\quad r^3/3+(2a/3)z+\xi f_r,\quad
       f_r=(r-a)z/\gamma .
\]
The determinant of this original linear system is
\(-a^2b\rho^2(a-b)/(2(3a-2\rho))\). The resulting true cubic null
bank is \(\langle d,f\rangle\); both original identities propagate to the
fifth row by construction. The quadratic decoder reproduces
\(1,Y,Y^2\) and kills \(d,f\) on their five physical values.

For an explicit guard, decompose a first-four-row vector as
\(p(c)+k d\); its prediction for the fifth row is \(p(r)+kz\).
The remaining fifth decoder pivot is
\(f_r-\operatorname{pred}(f)\). At \(z=0\) this is
\(-a r(r-\rho)/2\), so if \(r\ne 0,\rho\), the decoder is defined
near \(z=0\). All quantities below refer to these original rows.

## Distinct fifth clock

Let \(D_R\) be the true decoder and \(e_5\) the fifth coordinate
vector. For nonzero \(z\), if \(r\ne a,b,0,\rho\), the following
is an **extra** true quartic source:
\[
      D_R C f=(r-b)f_r D_R e_5,\qquad
      0\ne D_R e_5\in\mathbb R\cdot Y(Y-\rho).
\]
It is independent of \(J=D_R L f\), since exactly
\(J(\rho)=-a\rho^3/12\ne0\). The old cubic pure-clock deficit is
\(\sigma=Y^3-D_Rc^3=Y(Y-\rho)(Y-\zeta)\) and its clock prefix adds
an independent quartic leading coefficient. Thus these are genuinely
four separate source shapes \(\sigma,Y\sigma,D_R C f,J\), before
the paired pure-cubic primitive. This deformation does **not** add
only a high parameter concealing an unchanged three-shape system.

The cubic root and a genuine fifth-order mixed class both move:
\[
 \zeta(0)=r,\qquad \zeta'(0)=
 -\frac{2\rho(r-a)(r-b)}{a r(3b-2\rho)(r-\rho)},\qquad
 \omega=\frac{D_R C L f-\rho D_R L f}{Y(Y-\rho)},\qquad
 \omega'(0)=
 -\frac{\rho(r-a)(r-b)(2r-5\rho)}{6r(3b-2\rho)(r-\rho)}.
\]
The second quotient is constant as a polynomial in \(Y\). The exact
strict positive Jacobi-mesh box uses labels \((2,3,7,5)\) for
\((a,b,\rho,r)\); the independent rational interval replay bounds
both derivatives away from zero.

## Equal clock with an earlier rough stage

This is a different statement, allowing \(r=a\) or \(r=b\) while
the first four clocks remain distinct. The original new last row is
exactly \((1-\lambda)\) times the original truthful fifth row plus
\(\lambda\) times the earlier old row at that same clock, where
\(\lambda=z/d_{\rm earlier}\). The decoder pivot equals
\((1-\lambda)\) times its value at zero. For \(\lambda\ne1\)
this is a literal invertible lower triangular same-clock gauge.
The matrix \(S\) is the identity except for this row operation.
It commutes with \(C\), fixes the vector of ones, and
\(L'=SL S^{-1}=SL\) since the original last column is zero.
The decoder transforms by \(D_R'=D_R S^{-1}\). Every genuine word
in \(C,L\), not just the displayed low ones, therefore has identical
decoded output. At \(\lambda=1\) the denominator/rank is lost: there
is an actual duplicate old row, not a new regular depth-five actuator.
No assertion here is made for \(r=\rho,0\) or for singular earlier
frames.

## Replay

    sha256sum -c MANIFEST.sha256
    SYMPY_GROUND_TYPES=flint python3 -B symbolic.py
    python3 -B box.py

The first checker uses exact SymPy/FLINT expressions and explicitly
reconstructs the same-row arithmetic. The second uses exact rational
intervals on the pinned sibling Jacobi-box source. Printed interval
endpoints are summaries, not the validated comparisons.
