# Neither original calibration anchor can be a shared measured half or double

**Theorem.** In the real nineteen-stage ERK12 late-surplus full-spread one-adjoint-escape chart with head lengths \((2,3)\), an active shared root at the reverse half or double cannot be \(2t=c_5\) or \(zt=c_7\), where \(t=c_3,\ z=c_6/t\). Combining this with the [first-ten theorem](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md) leaves only \(0,rt,xt\), where \(r=c_8/t,\ x=c_{10}/t\). The theorem does not exclude another kind of shared root or an unrestricted nineteen-stage method.

The decisive distinction is between knowing an abscissa and knowing the measurement **at** that abscissa. The continued function \(F(X)/(X-\xi)\) cannot simply be evaluated at a shared \(\xi\) to obtain that measurement. Here the two original stage rows supply the missing value independently. This gives a third moment equation rather than the two available when the measured head value is unspecified.

## 1. A determinant which uses the actual measurement

In this chart the seven early clean labels are distinct. The additional early dirty alternative at a shared double has already been [excluded](../erk12-late-surplus-two-three-shared-double-extra-dirty-exclusion/README.md). Write \(\xi=u\) or \(\xi=v=2u-1\), \(d=1-u\), and \(F(X)=X(2X-1)(66X^4-132X^3+84X^2-18X+1)\). Denote the four known nonshared clean labels among \(0,2t,zt,rt,xt\) by \(S\), and the remaining two new nonshared early labels by \(i,j\). Define
\[
 \begin{split}
 B(X)&\coloneqq\prod_{s\in S}(X-s),\qquad
 H(X)\coloneqq B(X)(X-i)(X-j),\\
 P_*(X)&\coloneqq F(X)/(X-\xi),\qquad
 \kappa\coloneqq w_{\rm early}(\xi)-F'(\xi).
 \end{split}                                                     \tag{1}
\]
All six zeroes of \(H\) differ from \(\xi\). The [true shared-pool identity](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) says \(\kappa\ne0\). The actual primary interpolant is \(P=P_*+\kappa H/H(\xi)\). For \(j=3,4,5\), use the [three Hermite functionals](../erk12-late-surplus-two-three-prefix-hermite-law/README.md) on the scalar model:
\[
 (\ell_3,\ell_4,\ell_5)\coloneqq
 (m_3-3dm_2,\ m_4-8d^2m_2,\ m_5-20d^3m_2),\qquad
 m_j(f)=\int_0^1(1-X)^j f(X)\,dX.                           \tag{2}
\]
Since they annul \(P\), we have
\(\ell_j(P_*)H(\xi)+\kappa\ell_j(H)=0\). Write \(\kappa=n/h\) with the concrete nonzero denominator \(h\) below. Define
\[
 M_{jk}\coloneqq \ell_j(X^k B),\quad a_j\coloneqq\ell_j(P_*),
 \quad q_k\coloneqq\xi^k B(\xi)
 \qquad(j=3,4,5;\ k=0,1,2).                                 \tag{3}
\]
The coefficient vector of the monic \((X-i)(X-j)\) lies in the kernel of \(nM+h\mathbf a\mathbf q^\top\). The determinant is divisible identically by \(n^2\): by multilinearity two distinct columns proportional to \(\mathbf a\) give determinant zero. Since \(n\ne0\) physically, the actual necessary polynomial is
\[
 D\coloneqq n\det M+
   h\sum_{k=0}^2 q_k\det(M\text{ with column } k\text{ replaced by }\mathbf a)
 =0.                                                         \tag{4}
\]
This division takes place before reduction. The replay uses the displayed polynomial on the right without dividing by a possibly vanishing residue of \(n\). Multiplying \(B\) by a nonzero scalar multiplies this determinant by its cube, so scalar clearing of \(B\) is permitted.

## 2. Recover the two true readings without evaluating a pole

Introduce \(P_z=3z^2-15z+20\), \(D_5(X)=F(X)/X\). The two [original, regular calibration rows](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) give measured normalized readings \(W_2=-4/3,\ W_z=-z^3P_z/12\) and normalized affine slope
\[
 \Lambda'=\frac{8D_5(zt)/(z^2P_z)-D_5(2t)}{z-2}.           \tag{5}
\]
These are statements about actual rows, valid also when the measured denominator vanishes at an anchor. With a monic physical marker the conversion from normalized to physical reading is \(w=-3\Lambda'W/2\): the identity \(3\Lambda(Y)W_Y=-2Y D_5(tY)\) is the physical identity \((tY-\xi)w_Y=F(tY)\) after using \(\Lambda(Y)=\Lambda'(Y-\xi/t)\). The same scalar relates the original heads on **all** rows by their established normalization. Equation (5) gives, for either orientation,
\[
\begin{array}{c|c|l}
\text{anchor}&h& n\\ \hline
 \xi=2t & z^2P_z(z-2)&16D_5(zt)-hF'(\xi)\\
 \xi=zt &8(z-2)z^2 &-P_z\,z^5D_5(2\xi/z)-hF'(\xi).
\end{array}                                                   \tag{6}
\]
Here \(\xi\ne0,\ D_5(\xi)=0,\ z\notin\{0,1,2\}\); \(P_z\ne0\) over the reals. At the second anchor \(z^5D_5(2\xi/z)\) is an ordinary polynomial. No root value of the calibrated slope or of \(\kappa\) is being selected from the clock list. Equations (1)–(6) apply independently of the order of the two later new clean rows.

## 3. Two small univariate intersection checks

Use the three original clean-ten polynomials \(f_r(z,r,t), A_2(z,r,x), Z_q(z,r,t,x)\). Substitute \(t=\xi/2\) for the first anchor; for the second substitute \(t=\xi/z\), multiplying each polynomial by \(z^{\deg_t}\) first in the sense of homogeneous evaluation. In (4) one may use \(B=X(zX-2\xi)(zX-r\xi)(zX-x\xi)\) at this second anchor in place of the monic \(B\). The stage assumptions ensure \(z\ne0\).

At either anchor form
\[
 U_q(z)\coloneqq\operatorname{Res}_r\big(f_r,\operatorname{Res}_x(q,D)\big),
       \qquad q=A_2,Z_q .                                    \tag{7}
\]
The \(x\)-degrees are the fixed pairs \((2,3)\), \((3,3)\); the \(r\)-degrees are \((4,18)\). The second number is bounded by \(2\cdot3+3\cdot4\) or \(3\cdot3+3\cdot3\), as appropriate. All of these degrees survive at the stated places. Thus these projected equations are necessary before any specialization in the remaining \(z\).

For the third polynomial use the primitive integer \(N(z,t)\) from the [first-ten proof](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md): after removing the exact physically impossible factors \(z^{29}(z-2)^{17}\) from \(\operatorname{Res}_r(f_r,\operatorname{Res}_x(A_2,Z_q))\) in primitive normalization, it has bidegree \((149,125)\). At the first anchor \(V(z)=N(z,\xi/2)\) has degree at most 149. At the second, every nonzero monomial \(z^a t^b\) of \(N\) satisfies \(55\le a+125-b\le265\). Hence \(V(z)=z^{125}N(z,\xi/z)/z^{55}\) is a polynomial of degree at most 210, necessarily vanishing at any admissible nonzero \(z\). These support bounds are checked in characteristic zero, before replacing \(\xi\) or \(z\) by residues.

At \(\xi=1/2\) take the prime 107. For any of the four roots of the irreducible quartic take the place \(\xi=71\bmod109\) of its entire number field; this root is simple. In each case \(V\) retains its stated degree and nonzero constant coefficient. Therefore \(z\), being a root of a polynomial with a unit leader, is integral at any extending place. With \(\xi=2t\), the degrees of the three reduced equations \(U_{A_2},U_{Z_q},V\) are \(226,219,149\); with \(\xi=zt\), they are \(368,444,210\). In all eight combinations of anchor, orientation, and coefficient field the three polynomials have gcd one. They cannot share the reduced value of \(z\), even if its residue conceivably collides with an excluded clock. This proves the two claimed exclusions.

This is a written proof over the characteristic-zero fields with an exact arithmetic replay, not a new unrestricted bound or a native Lean theorem.
