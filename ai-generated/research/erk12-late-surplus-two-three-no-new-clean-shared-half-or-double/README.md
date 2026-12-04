# An active shared half or double must occur in the first ten stages

**Theorem.** In the real nineteen-stage ERK12 late-surplus full-spread one-adjoint-escape chart with head lengths \((2,3)\), if the affine marker's shared root \(\xi\) is the measured reverse half \(u\) or reverse double \(v=2u-1\), some **clean** stage among physical 1–10 has clock \(\xi\). In particular
\[
       \xi\in \{0,\,2t,\,zt,\,rt,\,xt\},
       \qquad (t,z,r,x)=(c_3,c_6/t,c_8/t,c_{10}/t).
\]
Both choices of later measured label, all five nonzero fixed roots, and both orders of the two new early clean rows are covered. Neither a shared root at an earlier clean, a shared root at a different measured label, nor width nineteen in general is excluded.

The [rigid census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) requires an early clean at the shared half. At the shared double the only alternative, an additional dirty representative and no early clean, is [already excluded](../erk12-late-surplus-two-three-shared-double-extra-dirty-exclusion/README.md). Thus it suffices to rule out the case where the first shared clean is 11 or 12. In that case the seven early clean labels are distinct: the five listed above, the shared root \(\xi\), and one other new label \(j\). In particular \(\xi\ne0,2t\), so the five nonzero fixed roots are exhaustive here.

## 1. Eliminate the unknown shared measurement and the unknown seventh clock

Let \(F(X)=X(2X-1)(66X^4-132X^3+84X^2-18X+1)\), \(P_*=F/(X-\xi)\), and define
\[
 B(X)\coloneqq X(X-2t)(X-zt)(X-rt)(X-xt),\qquad H(X)\coloneqq B(X)(X-j).
 \tag{1}
\]
The actual early clean readings at the six nonshared labels agree with \(P_*\). The [primary interpolant](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) is therefore \(P=P_*+\lambda H\), with \(\lambda\ne0\) by the physical shared-pool identity. The coefficient is not assigned any numerical value. This is the primary polynomial of a genuine grade-six input vanishing through 12; no arbitrary choice of measurement is being made.

Set \(d=1-u\), let \(m_i(P)=\int_0^1 (1-X)^iP(X)\,dX\), and use the three [Hermite functionals](../erk12-late-surplus-two-three-prefix-hermite-law/README.md)
\[
 (\ell_3,\ell_4,\ell_5)\coloneqq
 (m_3-3dm_2,\ m_4-8d^2m_2,\ m_5-20d^3m_2).                 \tag{2}
\]
They annihilate \(P\). Fixed-root quadrature gives
\(m_i(P_*)=\omega_\xi F'(\xi)(1-\xi)^i\) for \(2\le i\le5\):
at every other fixed node \(P_*=0\). Thus, up to the same nonzero factor \(m_2(P_*)\), the three evaluations on \(P_*\) are
\[
  \begin{cases}
  (-2d,-7d^2,-19d^3),&\xi=u,\quad 1-\xi=d,\\
  (-d,-4d^2,-12d^3),&\xi=v,\quad 1-\xi=2d.
  \end{cases}                                                \tag{3}
\]
In the first case use the linear combinations \(L=2\ell_4-7d\ell_3\), \(M=2\ell_5-19d^2\ell_3\); in the second use \(L=\ell_4-4d\ell_3\), \(M=\ell_5-12d^2\ell_3\). These each annihilate *both* \(P_*\) and \(P\), hence annihilate \(H\). The nonzero vector \((-j,1)\) is consequently in the kernel of
\[
    \begin{pmatrix}L(B)&L(XB)\\M(B)&M(XB)\end{pmatrix}.
                                                               \tag{4}
\]
Call its determinant \(D\). Its degrees in \(z,r,x\) are at most \(2,2,2\). This criterion does not reconstruct \(j\) or divide by a moment or determinant.

## 2. Three original necessary equations for \(t\)

Use the [original clean-ten equations](../erk12-late-surplus-two-three-finite-inlet/README.md) \(f_r(z,r,t)=A_2(z,r,x)=Z_q(z,r,t,x)=0\) and \(R_3=\operatorname{Res}_x(A_2,Z_q)\) in their supplied normalizations. From the actual affine calibration also use \(S(z,t;\xi)=0\) [as constructed here](../erk12-late-surplus-two-three-shared-double-extra-dirty-exclusion/README.md#2-combine-the-three-original-independent-necessary-conditions): its divided factors \(z-2\) and \(2t-\xi\) are nonzero in the case currently under consideration. Its degrees in \(z,t\) are 4 and 5.

Define \(N\) by removing the exact factors \(z^{29}(z-2)^{17}\) from the primitive integer polynomial \(\operatorname{Res}_r(f_r,R_3)\). These are excluded physical \(z\)-values, not assumed nonzero after reduction. This polynomial has degrees \((149,125)\) in \((z,t)\). Set
\[
 \begin{split}
 V(t)&\coloneqq\operatorname{Res}_z(S,N),\\
 U_q(t)&\coloneqq
   \operatorname{Res}_z\big(S,\operatorname{Res}_r(f_r,
                 \operatorname{Res}_x(q,D))\big),
        \qquad q=A_2,\ Z_q .
 \end{split}                                                   \tag{5}
\]
All three polynomials must vanish at an actual \(t\). Use Sylvester determinants with fixed, padded degrees: in \(x\) the pairs are \((2,2)\) and \((3,2)\); in \(r\) the pair is \((4,12)\) in both cases. Bounds on the degree in \(z\) for the last two inner polynomials are respectively \(128=4\cdot20+12\cdot4\) and \(112=4\cdot16+12\cdot4\), by the multihomogeneity of the resultant. Here the \(x\)-resultant degrees in \((z,r)\) are bounded by \((20,12)\) and \((16,12)\) from the input degrees. Keep the padded final degrees \((4,128)\) and \((4,112)\), even when the computed polynomials have smaller degrees. Specifically, padding a right polynomial of actual degree \(n\) to \(m\) multiplies the resultant by \(\operatorname{lc}_z(S)^{m-n}\); this factor is **included**, not divided out. This construction keeps (5) necessary even under specialized degree loss.

## 3. Certified reduction in characteristic zero

The fixed-root options here are the midpoint \(\xi=1/2\) and the four conjugates of the irreducible quartic \(D_4(X)=66X^4-132X^3+84X^2-18X+1\). For the midpoint use the prime 107. For all four conjugates work in \(K=\mathbb Q[e]/D_4(e)\), using the simple place \(e=71\bmod109\). In **each** coefficient field, \(V\) has exact degree 984 and exact valuation 45 at \(t=0\); both endpoints survive at the stated place.

Here is a short way to certify those endpoints without reconstructing the full large quartic-field polynomial. Factor the true \(N\) over the integers and check the product exactly. For each of the six factors \(f\), with its multiplicity, the midpoint calculation evaluates \(\operatorname{Res}_z(S,f)\) exactly. For the quartic use truncated polynomials to compute the first nonzero coefficient twice: once at \(t=0\), once at \(T=0\) after replacing each input \(g(z,t)\) by \(T^{\deg_t g}g(z,1/T)\). The reversed resultant is \(T^{5\deg_z f+4\deg_t f}\operatorname{Res}_z(S,f)(1/T)\), so its valuation gives the degree at the other end. All low coefficients are evaluated in characteristic zero in the basis \(1,\theta,\theta^2,\theta^3\), \(\theta=66e\), using its monic integer polynomial.

More explicitly, change \(z=k+1/Z\) homogeneously, choosing a small integer \(k\) so the leading coefficient of the transformed \(S\) is a unit for this formal **\(T\)-adic** or **\(t\)-adic** calculation (its constant term is nonzero in \(K\)). This determinant-\(-1\) coordinate change preserves the homogeneous resultant up to sign. Pseudo-reduce the transformed \(f\) modulo that degree-four polynomial, multiplying only by this unit, and take the determinant of their \(4\times4\) Bézout matrix, the coefficient matrix of
\[
       \frac{S(X)R(Y)-S(Y)R(X)}{X-Y}.
\]
The determinant differs from the desired resultant by a sign and powers of the leading unit; it has exactly the same valuation. The replay actually finds a nonzero coefficient at each asserted endpoint, not just zeros up to the truncation bound. Direct resultants of the same factors in the two residue fields confirm the original degrees and valuations there.

Consequently an actual \(t\ne0\) is a root of \(V/t^{45}\); its leading and constant coefficients are units at the indicated arithmetic place. The polynomial and its reciprocal show that \(t\) and \(t^{-1}\) are both integral at every extending place, so reduction gives a **nonzero finite** \(\bar t\). The three fixed-degree polynomials (5) reduce independently. In the midpoint case the two padded \(U\)-degrees are 816,936 in both orientations. For the quartic they are 815,935 in the half orientation (these smaller reduced degrees are harmless here), 816,936 for the double. In all four computations the monic triple gcd with \(\bar V\) is exactly \(t^{40}\). It has no nonzero root, which rules out the asserted clock placement. No free real tableau coefficient is specialized at the prime.

This is a written characteristic-zero proof with exact replay, not a native Lean theorem.
