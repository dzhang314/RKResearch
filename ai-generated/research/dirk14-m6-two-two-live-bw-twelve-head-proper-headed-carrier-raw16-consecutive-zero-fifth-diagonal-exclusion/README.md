# A zero fifth diagonal cannot reach the consecutive sixth at the raw16 carrier

**Theorem (real, scoped).** Consider an original real 19-stage ordinary lower triangular order-14 Runge–Kutta tableau with full \(E_{11}\), actual \(M_6(2,2)\), both numerical \(q,bw\) pools live, twelve actual heads and an escaping fourth, a unique proper formal headed mark, and a proper shared headed carrier with weighted retained inverse root at raw16. Retain literal raw19 and compensate only the actual earlier pivot18. Suppose the sixth distinct nonzero weighted detection is a genuine consecutive new exterior at raw12. Then \(A_{13,13}\ne0\). No assumption on \(A_{15,13}\) is made. Interposed rows and unrestricted width 19 remain separate.

The [two-zero-diagonal theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-diagonals-exclusion/README.md) has already excluded concurrent zero diagonals at raws 13 and 12. We prove the remaining case: a zero fifth diagonal and a nonzero sixth diagonal. The argument reduces the earlier fifth clock to two small curves; on each physical branch, the same earlier moments would have to satisfy two incompatible first-order recurrences.

## 1. The causal scalar moment recurrence

Use the original [first four](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fourth/README.md) and [fifth](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md) equations. In the inverse order after the single actual compensation, write \(1,x,y,u,v,z\) for the distinct nonzero weighted clocks at raws 17 down to 12. The carrier is at \(x\). Denote the normalized actual matrix by \(T\), the weighted vector by \(\beta\), the cubic primitive error by \(\ell R\), and the additional carrier vector by \(U\). At the exterior clocks \(s\in S\coloneqq\{1,y,u,v,z\}\) use the genuine nonzero ratios \(B_s=(\ell R)_s/\beta_s\). Let \(I\) be integration from zero. Assume the fifth diagonal is zero and denote the nonzero sixth diagonal by \(\nu=T_{12,12}\).

For an anchored polynomial \(g\) of degree at most six, choose \(q_g\) of degree at most two interpolating \(g(s)/B_s\) at \(1,y,u\). Then \(\ell R q_g+\kappa U\) matches \(\beta g\) on the whole actual prefix through \(u\): the remaining weighted carrier coordinate \(x\) determines \(\kappa\), and both vectors vanish at literal raw19. The [paid grade-six scalar error and advance](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md#1-genuine-pure-grade-seven-budget-in-both-chronological-orientations) lie in \(R\mathcal P_3+\mathbb R U\), where \(\mathcal P_j\) is the space of polynomials of degree at most \(j\). Thus the normalized advance of their difference on the exterior coordinates is \(Ig(s)/B_s\) plus a cubic. The actual advance of that difference is zero through \(v\) by triangularity and the zero fifth diagonal. At \(z\) it equals
\[
 \tau\bigl(g(v)/B_v-q_g(v)\bigr)+\nu\bigl(g(z)/B_z-q_g(z)\bigr),
 \qquad
 \tau\coloneqq\frac{T_{12,13}\beta_vB_v}{\beta_zB_z}.               \tag{1}
\]
This uses the actual physical input \(T_{12,13}\), not a fitted substitute for it.

Let \(\lambda_s=\prod_{t\in S,\ t\ne s}(s-t)^{-1}\). These weights annihilate every cubic on the five distinct nodes \(S\). Multiplying (1) by \(\lambda_z\) therefore gives the functional \(\sum_s\lambda_s Ig(s)/B_s\). The right side, as a functional on the five values \(g(s)/B_s\), annihilates quadratics. Every such functional has weights of the form \(\lambda_s(a+bs)\): the two independent choices \(\lambda_s,s\lambda_s\) span a two-dimensional space. Its coefficient at \(z\) gives \(a+bz=\nu\); its coefficient at \(v\) is \(\lambda_z\tau\).

For completeness, the genuine fifth commutator on the anchored hull \(p_5=X(X-1)(X-x)(X-y)(X-u)\) vanishes globally when the fifth diagonal is zero. Put \(t=T_{12,13}\beta_v/\beta_z\). At the actual sixth it gives
\[
                 (z-v-\nu)t p_5(v)=\nu^2p_5(z).                 \tag{2}
\]
This independently forces \(t\ne0\) and \(z-v-\nu\ne0\) under \(\nu\ne0\). The contradiction below uses the full scalar recurrence, so does not require an additional elimination with (2).

Define the moments \(m_n\) and their earlier-only differences \(d_n\) by
\[
 m_n\coloneqq\sum_{s\in S}\lambda_s\frac{s^{n+1}}{B_s},
 \qquad
 d_n\coloneqq m_{n+1}-z m_n
  =\sum_{s\in S\setminus\{z\}}
       \frac{s^{n+1}}{B_s\prod_{t\in S\setminus\{s,z\}}(s-t)} .    \tag{3}
\]
For \(g=X^{n+1}\), the paid relation above is
\[
 \left(\frac1{n+2}-b\right)m_{n+1}=a m_n,\qquad 0\le n\le5.       \tag{4}
\]
Let \(\xi=\nu/z\ne0\). Eliminating \(m_n,m_{n+1}\) between adjacent rows of (4) using (3) and \(a+bz=\nu\), by multiplication and subtraction only, gives
\[
 L(k)d_{k-1}=k\,R_0(k)d_{k-2},\qquad k=2,3,4,5,6,               \tag{5}
\]
where
\[
              L(k)=(1-\xi k)(1-b(k+1)),
       \qquad R_0(k)=a(1-\xi(k+1)).
\]
In particular \(L\) is not the zero polynomial, even if one of its values is zero. For example, the undivided adjacent-row identity before clearing the adjacent integer denominators is
\[
   \left(\frac{z}{n+2}-\nu\right)
   \left(\frac1{n+3}-b\right)d_{n+1}
   =a\left(\frac{z}{n+3}-\nu\right)d_n .
\]
No moment or factor \(1-\xi k\) has been inverted.

## 2. An equation in the earlier fifth clock only

The genuine earlier zero-diagonal fifth satisfies \(K_2(v)=0\), with
\[
 \begin{aligned}
 D&\coloneqq X-y-(1+\omega)(\phi-y),\\
 G&\coloneqq(1+\omega)\mu Xp_4,\qquad W\coloneqq G-DIp_3,\\
 K_2(X)&\coloneqq
 \frac{N(X-u-\delta)G(X)+\delta^2(1+\omega)u(u-x)(X-1)W(X)}
 {X^2(X-1)(X-u)} .
 \end{aligned}
\]
Indeed the two *original fifth* commutators give \(D(v)S_3=G(v)\), \(S_4=(v-y)S_3/(1+\omega)\), and \((v-u-\delta)S_4=-\delta^2u(u-x)(v-1)(v-y)B_v/N\). Hence \(D(v)\ne0\), \(B_v=W(v)/D(v)\ne0\), and the displayed quotient vanishes at \(v\). For its exact monic divisibility and proof that \(K_2\) is nonzero in the first-four bank, use the [independent quadratic reduction](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-diagonals-exclusion/README.md#independent-quadratic-reduction). The facts about \(K_2\) itself use neither the old fifth-tap zero nor an actual second root. In particular a loss of the leading term of \(K_2\) is still admissible at this point.

For \(n=0,\ldots,5\) let \(r_n\) interpolate \(s^{n+1}/B_s\) on \(1,y,u\), and use the exact ordinary quotient
\[
 H_n(X)\coloneqq\frac{X^{n+1}D(X)-W(X)r_n(X)}{X(X-1)(X-y)(X-u)}.
\]
The numerator is anchored and vanishes at \(1,y,u\) by the actual \(W(s)=D(s)B_s\). Thus \(\deg H_n\le3\), and the earlier weights in (3) give \(d_n=vH_n(v)/W(v)\). The common factor is nonzero. The five equations (5) are a homogeneous linear system for the three coefficients of \(L\) and two coefficients of \(R_0\). Its determinant, using \(H_n(v)\) in place of \(d_n\), must vanish.

Clear a common earlier coefficient denominator and remove only its factors and the following nonzero earlier factors:
\[
 x,\ x\pm1,\ x-2,\ 2x-1,\ \omega,\ 1+\omega,\ q_2,\ d_*,
 \ N,\ u,\ u-1,\ u-x,\ u-y,\ \text{fourth slope}.
\]
The amplitude denominators at \(1,y\) are the earlier guarded \(B_1,B_y\). After these removals the 5-by-5 determinant factors, up to nonzero constant, as a fourth power of the clock variable, the square of the cleared \(W/X^2\), and a quintic \(D_5\) with \((X,\omega,x)\)-degrees \((5,9,24)\). Both removed clock factors are physically nonzero at \(v\). The exact padded fifth resultant of \(K_2,D_5\), after the same earlier saturation, is proportional to \(J_1^3J_2^2\), where \(J_1,J_2\) have \((x,\omega)\)-bidegrees \((3,1),(6,2)\) and are given in [proof-data.json](proof-data.json). The resultant is computed **without** removing the leading coefficient of \(K_2\). Thus a finite common fifth gives \(J_1=0\) or \(J_2=0\) even under a true degree drop.

## 3. Close the two earlier curves

**The curve \(J_1=0\).** Its two coefficients in \(\omega\) are coprime in \(x\), so it determines \(\omega\) by division by its linear coefficient in every actual fibre. Substitution into the original \(K_2\) gives \(K_2(x)=0\). The actual \(v\ne x\) would force \(K_2\) to be quadratic, and Vieta gives \(v=-[X]K_2/[X^2]K_2-x\). Substitute this value in \(D_5\). The replay verifies that the entire nonzero numerator has factors only from earlier nonzero guards or the actual \(v,v-1,v-x,v-y,v-u,D(v),W(v)\) guard numerators. Thus there is no physical fifth on \(J_1\).

**The ordinary part of \(J_2=0\).** First assume the leading coefficient of \(K_2\) is nonzero. Write \(m_0^*+m_1^*X\) for the polynomial pseudo-remainder of \(D_5\) modulo \(K_2\) after removing only previously guarded factors and that leading coefficient. When \(m_1^*\ne0\), the actual fifth satisfies \(v=-m_0^*/m_1^*\). The replay checks all ten 3-by-3 minors of the matrix with row
\((H_{k-1},\,kH_{k-1},\, kH_{k-2})\)
on this branch: pseudo-reduce each minor modulo \(K_2\) to \(c_0+c_1X\), and verify that \(J_2\) exactly divides \(m_1^*c_0-m_0^*c_1\). Thus the earlier \(d_n\) admit a nonzero relation
\[
       (\alpha_0+\alpha_1 k)d_{k-1}=\eta k\,d_{k-2},
                         \qquad k=2,3,4,5,6.                    \tag{6}
\]
If at least two of \(d_1,\ldots,d_5\) are nonzero, \(\eta\ne0\): otherwise the nonzero affine polynomial \(\alpha_0+\alpha_1 k\) would have two distinct roots. Moreover not all of \(d_0,\ldots,d_3\) vanish, by the Vandermonde determinant on the four distinct nonzero earlier nodes in (3), whose four weights are nonzero. From (6) a nonzero \(d_j\) propagates to each later moment through \(d_5\), since \(k\eta\ne0\). Hence at least three of \(d_1,\ldots,d_5\) are nonzero.

Equations (5) and (6) now force the polynomial identity
\(\eta L=R_0(\alpha_0+\alpha_1 k)\): the difference has degree at most two and vanishes at three distinct \(k\). This is impossible if \(a=0\), since \(L\ne0\). Otherwise \(R_0\) has root \(k=\xi^{-1}-1\). This is not the root \(\xi^{-1}\) of the first factor of \(L\); its insertion into the second factor forces \(b=\xi\). But \(a+b z=\nu=\xi z\) then gives \(a=0\), the contradiction.

**The finite exceptions on \(J_2=0\).** Projection in \(\omega\) of \(J_2\) against the leading coefficient of \(K_2\), or against \(m_1^*\), gives saturated degrees 15 and 82 in \(x\). If those two coefficients are nonzero but at most one \(d_1,\ldots,d_5\) is nonzero, four of the five physical numerators \(H_n(v)\) vanish. The replay pseudo-reduces each \(H_n\) to \(h_0+h_1 X\) and projects \(J_2\) against \(m_1^* h_0-m_0^*h_1\). For each omitted index the gcd of its four norms has degree 62. The seven irreducible factors needed for all exceptions, including a real-impossible \(x^2-x+1\) factor, are in [proof-data.json](proof-data.json); their irreducibility is independently checked by intersecting factor-degree sets at full-degree square-free finite reductions.

For each of the six remaining original \(x\) fields, compute the actual \(\omega\) gcd with \(J_2\) under the indicated exceptional equations, including each four-zero subset. The gcds are constant or linear, so every remaining \(\omega\) is recovered in its original characteristic-zero field. There use the *original* \(K_2,D_5\) with their true specialized degrees, and remove roots only if they violate a known physical guard. The only remaining field has degree eight (leading coefficient \(1026\)). Its common fifth polynomial is a square of a linear factor in that original field. At its square-free root, all ten original 3-by-3 minors vanish and all five \(d_1,\ldots,d_5\) are nonzero. Thus (6) holds again and the same shifted-root contradiction applies. The fifth-root multiplicity and the claimed zeros are verified exactly, not inferred from residue collisions.

Together these conclusions exclude the consecutive actual sixth whenever its fifth diagonal is zero, as claimed.

## Replay

Standard uses cardinal interpolation, sparse integer resultants, and subset expansion of the small determinants. Direct uses Newton interpolation, exact synthetic division at \(u\), and Leibniz expansion. For a symbolic quadratic, the direct resultant uses the linear pseudo-remainder and restores the exact padded resultant by polynomial division by the appropriate leading-coefficient power; this is an identity before specialization, not an extra assumption at a degree drop. The low-field tests in both modes are exact characteristic-zero polynomial gcds. This is a written proof with exact arithmetic certificates, not Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
