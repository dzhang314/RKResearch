# A genuine five-rough Runge–Kutta inlet at a real spectral cut center

Can the terminal cut conditions of the six-measured construction coexist with genuine early Runge–Kutta stages? Yes at the level of a ten-row prefix: a single real center gives both a degree-thirteen scalar quadrature satisfying the spectral equations and a causal ten-row tableau whose **85 original stage weight vectors through tree size seven** have the prescribed profiles. The first measured nonorigin stage is row 8, after five rough stages, and its diagonal is nonzero. However, the other two early rough abscissae cannot supply the required residual masses for this center and prefix. No order-fourteen tableau or new unconditional stage bound follows.

## Why insert a fifth rough stage?

In the [four-rough construction](../dirk14-four-rough-spectral-center-fourteen-cuts/README.md) the scalar variables are four virtual sites \(z_i\), their nonzero projective values \(D_i\) with \(D_4=1\), the first late rough clock \(v\), and the first nonorigin measured clock \(s\). Write \(P\) for the monic quartic with roots \(z_i\); the remaining measured clocks \(m_1,m_2,m_3\) and scalar weights are supplied by the degree-thirteen quadrature. We retain the *eight independent spectral equations* in that construction, allowing \(s\) to move. In particular the spectral identity gives the omitted integrated pairing at prefix 13, not just an interval enclosing zero.

After four rough stages a genuine first nonorigin measured row must have zero diagonal, hence \(\int_0^s XP(X)\,dX=0\), by the [adjoint argument](../dirk14-four-rough-measured-diagonal-via-adjoint/README.md). Adding this integral to the eight equations produces a certified real root near \(s=0.57956763098\); its nine-variable Jacobian determinant is about 0.0344112. Even there, compatibility of the first **three** actual rough stages and one further rough clock with the first measured row fails. The [degree-sixteen clock classifier](../dirk14-three-rough-clock-classification-and-center-inlet-veto/README.md) gives six real ordered ratios. For each, the two necessary linear quadrature equations for the fourth clock have nonzero determinant (absolute value at least \(6.56\cdot10^{-15}\)). This is a check at one real root, not a general exclusion of four rough stages. The third-clock and mark formulas also occur in the [earlier forward-inlet calculation](../dirk14-seven-row-four-rough-forward-inlet-rigidity/README.md); what is tested here is a different spectral center.

## Building the first eight rows, not just prescribing their abscissae

Number the physical stages as origin, hidden, five roughs, first measured. Normalize the clock by the first rough abscissa \(x\ne0\). Thus the normalized clocks are \(0,2/3,1,y,z,w,k,s/x\). The normalized mark polynomial is \(T(t)=P(xt)/P(x)\); write \(Jp(t)=\int_0^t p\). On the first three roughs the standard inlet relations are
\[
 z=-\frac{y(y+1)}{y^2-4y+1},\quad
 T(y)=\frac{y^3(y-2)}{1-2y},\quad
 T(z)=\frac{y^3(y-2)(y+1)^2(5y^2-14y+5)}{(y^2-4y+1)^4}.
\]
On a normalized rough stage at \(r\), with \(F=T(r)\), give the hidden stage weight \(3F/4\); the origin tap enforces the row sum. Let \(D\) denote the lower-triangular submatrix of taps from roughs to roughs (distinct from the scalar values \(D_i\)). Its moments on the first four rough donors are
\[
 (D\mathbf r^j)_i=\frac{r_i^{j+1}-F_i}{j+1}
   +\mathbf 1_{j=4}\eta F_i(r_i-1),\quad 1\le j\le4,\qquad
 (D\mathbf F)_i=\zeta F_i(r_i-1),
\]
where powers are entrywise, \(\eta=-(y-1)^2/[10(y-2)]\), and \(\zeta=(y^2-4y+1)/[2(y-2)(2y-1)]\). On rough number \(i\le4\), solve on the available rough donors for the first \(i\) power moments. The preceding identities for \(y,z\) pay the remaining moments for the first three; the marked moment on rough four is the next equation. For rough five, solve the first four moments on the **old four** rough donors and give its own diagonal the literal value zero. If \(I\) is the quartic interpolating \(I(0)=0\) and \(I(r_i)=T(r_i)\) on the four old roughs, the one remaining equation ensuring the marked moment on row five is
\[
 JI(k)-T(k)JI(1)+(\eta I_4-\zeta)T(k)(k-1)=0 .
\]
This follows by applying the four solved power moments to \(I\); \(I_4\) denotes its leading coefficient. Thus this is an original row constraint, not a small fitted diagonal subsequently set to zero.

The measured row must integrate powers through degree five and kill the rough mark and its first clock multiple. Give it zero tap to the hidden stage. In **physical** coordinates its own tap \(d\) and the origin tap \(a_0\) are then
\[
 d=\frac{J(XP)(s)}{sP(s)},\qquad a_0=\frac{JP(s)-dP(s)}{P(0)}.
\]
Indeed the measured row integrates \(P,XP\), but the mark on its actual donors is zero at \(0,s\) and proportional to \(P\) at the five rough sites. Let \(B\) be the physical hull of the four old roughs. Exactness on \((X-xk)B\) fixes the fifth rough clock:
\[
 xk=\frac{J(XB)(s)-dsB(s)}{JB(s)-a_0B(0)-dB(s)}.
\]
The remaining five taps are the unique solution for the first five scalar monomials on the five rough donors. Division by the five-node hull gives the sixth monomial and hence the two marked cancellations exactly.

We now have twelve equations in twelve variables: the eight spectral equations; the two required quartic values on the second and third roughs; and the two literal marked row equations just described. A strict interval contraction on a box of radius \(10^{-142}\) gives a real simultaneous root with Jacobian determinant about \(1.7799283\cdot10^8\). Here
\[
 s\simeq0.57498395256,\qquad
 (x,xy,xz,xw,xk)\simeq(0.38425191,0.14749154,0.52600359,0.63401283,0.06126376).
\]
The measured diagonal is \(d\simeq0.04399189138\); the integral forced to vanish after four roughs instead lies near \(-3.7994162\cdot10^{-5}\). The physical prefix is obtained by multiplying the normalized coefficient matrix by \(x\), including the hidden trapezoidal row. All the moment and division denominators used in constructing it are separated on the box.

## The two high actions and the original trees

For the normalized tableau let \(\mathbf h=A\mathbf c^2-\mathbf c^3/3\) and \(\mathbf f=A\mathbf h\). The vector \(\mathbf h\) is supported only at the hidden stage. At the roughs \(\mathbf f\) has values \(T(r)/27\); at the measured stages and origin it is zero. We need both \(A\mathbf c^5-\mathbf c^6/6\) and \(A(\mathbf c\odot\mathbf f)\), disregarding the single hidden entry, to be a cubic times the same vector \(f_i/(c_i-\tau)\). A floating determinant would not suffice.

We use the [exact five-rough interpolation identity](../dirk14-eight-row-five-rough-moving-real-inlet/README.md). On the first four roughs \(JI/T\) has affine interpolant \(L\). The displayed fifth rough equation gives \(JI(k)/T(k)=L(k)\). Thus the quotient \((JI-TL)/\prod_{i=1}^4(X-r_i)\), which is affine, vanishes at \(k\). Up to the nonzero factor \(-\prod_{i=1}^4(-r_i)\) this is the linear factor in the linked squared determinant identity. Its slope is separated here. Consequently the two linear equations for the pole have zero cross-determinant **exactly**. Their two fourth divided differences in primitive coordinates have absolute values about 2.70341 and 0.0146432; either fixes the same pole. In physical coordinates \(x\tau\simeq0.31973899901\). Both fitted cubic numerators are nonzero there. The replay rechecks all six polynomial specializations proving the generic identity, every rational-function inversion in that verification at this actual box, and the equation for the genuine fourth rough mark in the quadratic algebra.

The ninth row is a fresh rough site, here \(7/10\) in physical coordinates. The nine donors are powers \(1,\mathbf c,\ldots,\mathbf c^5\) and \(\mathbf h,\mathbf f,\mathbf c\odot\mathbf f\), using the new diagonal as one of the nine coefficients. Their determinant is nonzero. Solve its nine moment equations using the two cubics and then use the same nine donors to append the measured row at \(m_1\). This constructs **ten actual causal rows**. The ninth physical clock is an example, not yet the support demanded by the cut model.

For each rooted tree of size \(n\le7\), subtract the scalar profile \(n\mathbf c^{n-1}/t!\) from its stage weight vector. The residual is zero for \(n\le3\), a multiple of \(\mathbf h\) for \(n=4\), in the span of \(\mathbf h,\mathbf f\) for \(n=5\), and in the span of those two vectors and \(\mathbf c\odot\mathbf f\) for \(n=6\). For \(n=7\) it is a multiple of \(\mathbf h\) plus a cubic times the common simple-pole vector. These follow inductively: extending a tree uses exactly one of the verified power or marked matrix actions, multiplying low profiles multiplies the polynomials, \(\mathbf f=(\mathbf c-\tau\mathbf 1)\odot\mathbf g\), and any term containing the singleton \(\mathbf h\) stays on that singleton under entrywise multiplication. At the origin and measured rows the marked corrections vanish. Because the hidden tap of the measured stage is zero, no hidden term is transferred there by extension. The replay also enumerates all \(1+1+2+4+9+20+48=85\) original weight vectors, verifies their span memberships on all ten physical rows, and separates the determinants used to recover the coefficients. This is an inlet profile statement, **not** a claim of output order seven.

## Why the remaining two early supports cannot complete this inlet

Seven early roughs in the six-measured residue construction would have a hull \(B_7\) satisfying \(B_7(z_i)=\kappa(z_i-x\tau)/(\Omega_i D_iP'(z_i))\) for one nonzero constant \(\kappa\). Here \(\Omega_i\) are the virtual quadrature weights. Five actual roughs are fixed; let \(B_5\) be their physical monic hull. Any two others, in any order and even complex, give a quadratic \(B_7/B_5\). Therefore the cubic interpolating the four numbers
\[
 \frac{z_i-x\tau}{\Omega_i D_iP'(z_i)B_5(z_i)}
\]
must have zero leading coefficient. Instead that coefficient lies in \((956539104.93,956539104.94)\). This rules out the join even **before** requiring one additional early clock to solve the prefix-10 cut equation. It does not rule out other spectral roots, scalar geometries, pole or mark constructions, or twenty-stage DIRK methods.

**Replay:** run `python -B replay.py` with python-flint and the pinned neighboring packets, and compare `expected.txt`. The contraction is an outward real certificate; the higher trace identity is exact polynomial algebra. Neither is a Lean formalization.
