# A saturated characteristic-23 check of the remaining rank-12 chart

This is one step in the [complete characteristic-zero exclusion](README.md); statements about remaining cases below refer only to this step.

**Scope.** This is an exact modular check of the necessary centered-cube and stage-four leading-factor equations on the regular adjacent-terminal-double clock chart. It proves emptiness on that chart over the algebraic closure of \(\mathbb F_{23}\). It is **not** a characteristic-zero exclusion and not an ERK stage bound. The V5 exact characteristic-zero proof and finite list are unchanged.

### Three denominator-cleared pairs

Write \(r=r_6(x)\), \(\zeta=rz\), and choose \(d,u,v\) so that \(u/d=S-z\), \(v/d=V/z\). Put \(\lambda=r^3d\), evaluating \(d,u,v\) at \(z=\zeta/r\), and let \(A=\lambda c_2\), \(B=\lambda c_3=r^3u-A\). Work modulo the monic relations
\[
 r^5R(x,\zeta/r)=0,\qquad A^2-r^3uA+\lambda r^3v=0 .
\]
Thus the algebra over \(\mathbb F_{23}[x]\) is free on the twelve \(\zeta^i A^j\), \(i<6,\ j<2\). Write \((Y_0,\ldots,Y_4)=(0,A,B,Z,X)\), \(Z=\lambda z,\ X=\lambda x\). For the scaled nodal polynomial \(\prod_i(y-Y_i)=\sum_j \pi_j y^j\), compute
\[
 P_i=\prod_{j\ne i}(Y_i-Y_j),\quad
 J(Y)=\sum_{j\ge1}\pi_j\sum_{h=0}^{j-1}\frac{60}{j-h}\lambda^{j-1-h}Y^h,\quad
 D_{ij}=\frac{J(Y_i)-J(Y_j)}{Y_i-Y_j}.
\]
The divided difference is a polynomial; the stage mass is \(J(Y_i)/(60P_i)\). Put
\[
 \begin{aligned}
 U&=\lambda D_{01}^2+120 BZX J(A),&
 T&=AB(A-B),& P&=Z+X-A,\\
 H&=120ABZX(A-Z)(A-X)J(B)-B(A-Z)(A-X)(U-\lambda D_{02}^2)
       -ZX(A-B)(U-\lambda D_{12}^2),\\
 F_{ij}&=TP(U-\lambda D_{ij}^2)+H(Y_i+Y_j-A),&
 \delta&=7200\lambda TP.
 \end{aligned}
\]
Indeed the singleton-pair formula with scaled coefficient parameters gives \(W_{ij}=(Y_i-Y_j)^2F_{ij}/(\delta P_iP_j)\): the first and second row-sum equations solve for \(U\) and \(H\) after clearing their known pivots. Only \(F_{12},F_{13},F_{23}\) are used. For the centered cubic, the unscaled expression is the sum of the terms with \(W_{ab},W_{az},W_{bz}\); combine the last two path terms using \(A_{31}=b-A_{32}\), \(A_{32}=W_{ab}/m_b\). Clear the common denominator after multiplying by \(\lambda^4\). For the leading-factor residual replace \(a A_{32} A_{43}\) by \(a W_{ab}W_{bz}/(m_b m_z)\), and use \(\lambda^4 q_i,\lambda^5 l,\lambda^7 k\) to clear its pole coefficients. The resulting residuals are related to their direct unscaled earlier definitions by products of paid divisors. At the regular calibration \((x,z,a,b)=(2,8,22,17)\bmod23\) both equalities were also independently checked by direct pair interpolation.

### Exact modular saturation, not a lifted identity

The three scaled pair polynomials have maximum coefficient \(x\)-degree \(388\); the two residuals have degrees \(881,1239\) in the fixed rank-twelve basis. For each residual remove scalar coefficient content, take its quadratic norm to the sextic, remove scalar content there, and compute the determinant of multiplication in the sextic by fraction-free elimination. Retain the roots of every removed content factor in that projection. The primitive determinant degrees are \(8056,11342\). The intersection of the two projected supports consists of 30 distinct irreducible \(x\)-polynomials over \(\mathbb F_{23}\), of degrees
\[
 1^{(11)},\ 2^{(8)},\ 3,\ 4^{(2)},\ 5,\ 6,\ 8,\ 9,\ 11,\ 15,\ 18,\ 28 .
\]
A solution must have one of these \(x\)-coordinates: vanishing of a residual at an algebraic point forces its quadratic norm and thus its multiplication determinant to vanish, unless one of the retained content factors has already vanished.

In each residue field form the image of the joined multiplication maps of the two residuals, a \(12\times24\) presentation. The scalar guard removes six factors. In each of the other 24, reduce \(g^{12}\) against that image, where \(g\) is the product of the remaining paid quantities: scaled geometry, pair and tail pivots, the mass numerators, the regular clock differences, and their noncoincidence with \(1\). Every reduction is zero. Equivalently the guard is nilpotent on each residue quotient, so there is no point where the two residuals vanish and the guard is nonzero. Computation used exact finite-field polynomial and matrix operations; characteristic zero and Lean were not asserted.

This does not provide a characteristic-zero lift. A regular exact point can specialize onto a guard zero, even with degree preservation (for example \(x-1=0,\ g=x+22\) in the fiber \(23\)), or have no affine reduction at the selected prime. A next exact check should lift a guard-power identity \(UC+VL=g^N\) in the monic rank-12 algebra or certify exact saturation of the polynomial module. No such identity, full characteristic-zero list, or solver tableau is presently supplied.

A second regular modular survivor would show that the emptiness is prime-specific, but a second empty modular chart would still not distinguish characteristic-zero impossibility from roots lost to a guard or to infinity at both primes. Another prime is useful chiefly as input to reconstructing an exact guard-power identity or tracking certified good reduction, not as a redundant emptiness test.
