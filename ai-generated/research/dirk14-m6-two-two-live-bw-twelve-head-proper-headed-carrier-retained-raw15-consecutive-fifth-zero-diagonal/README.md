# Real DIRK14: a retained raw15 carrier forces a zero fifth diagonal in the consecutive proper chart

**Theorem.** Take the original real order-14 width-19 \(M_6(2,2)\) chart with full \(E_{11}\), both live numerical pools, twelve heads, escaping fourth, a unique proper formal mark \(a\), and a four-amplitude shared proper headed carrier \(\theta\) whose only weighted inverse retained raw is literal raw15. Keep raw19 and compensate only raw18. Suppose actual raws 14 and 13 are distinct new nonzero weighted exterior detections, the fourth and fifth, with no interposition. Then the literal fifth diagonal \(A_{13,13}\) is zero. The earlier true third carrier may have a zero head ratio. No other fourth/fifth placement or stage-count bound is asserted here.

The proof adapts the exact fifth-diagonal elimination at raw16. When the carrier moves from the second to the third detection, the fourth scalar equations do not change, but the **two exterior interpolation clocks do**. The new eliminated square is still valid even where the third carrier's ratio vanishes.

## 1. The actual fourth is unchanged; the fifth samples are different

The [retained-root ordinal theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) gives weighted nonzero normalized clocks \(1,x,y\) at physical raws \(17,16,15\), with \(y\) now the carrier. Let \(u,v\) be the clocks of the actual exterior raws \(14,13\), and \(\delta,\epsilon\) their normalized diagonals. Use \(T\) for the true compensated normalized matrix, \(H=\ell R\) and \(B_s=H_i/\beta_i\) at each named row. By the [actual third commutator](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md), the third diagonal is zero regardless of its ratio. Let
\[
 \begin{aligned}
 q_2&\coloneqq x^2-4x+1,\quad m\coloneqq(x-2)(2x-1),\quad
 y=-x(x+1)/q_2,\quad \mu\coloneqq q_2/(10m),\\
 \phi(X)&\coloneqq (6(1-x)^2 X-x(x+1))/(5m),\quad
 \alpha(X)\coloneqq\phi(X)-y,\\
 p_3(X)&\coloneqq X(X-1)(X-x),\quad p_4(X)\coloneqq(X-y)p_3(X),\quad
 p_5(X)\coloneqq(X-u)p_4(X),\quad L\coloneqq Ip_3 .
 \end{aligned}                                                       \tag{1}
\]
Here \(I\) integrates from zero. The genuine early error identity \(Ip_4-\alpha L=\mu Xp_4\) holds, and \(Tp_3\) on the actual weighted scalar input vanishes through raw15. The normalized raw15 scalar input \(\beta_{15}p_3(y)\) is nonzero despite any zero of \(B_y=-L(y)\).

At the actual fourth set \(S=(T(\beta p_3))_{14}/\beta_{14}\). Its true \(p_4\) advance is \(\delta p_4(u)\); all predecessor inputs are zero. The third commutator at raw14 gives \((u-y-\delta)S=\delta p_4(u)\) from just the literal \(y\) tap. The pure degree-four scalar error gives \(\alpha(u)S=(\delta-\mu u)p_4(u)\). Consequently
\[
 \delta^2-(u-\phi(u)+\mu u)\delta+\mu u(u-y)=0 .
\]
Its constant is nonzero, so \(\delta\ne0\), \(S\ne0\), and \(u-y-\delta\ne0\). With \(\omega\coloneqq\delta/(u-y-\delta)\) we obtain
\[
 \delta=\frac{\omega(u-y)}{1+\omega}=\omega\alpha(u)+\mu u,\qquad
 N\coloneqq B_u=\omega p_4(u)-L(u)\ne0 .
\]
This is the same computation as the [earlier literal fourth calculation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fourth/README.md#2-an-actual-undivided-nonzero-diagonal-equation); it never divided by \(B_y\). Likewise the [real nonzero-slope argument](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md#2-the-two-exceptional-scalar-coefficients-are-guarded) for \(u=[y+(1+\omega)(\phi(0)-y)]/[1-(1+\omega)(\phi'+\mu/\omega)]\) uses only these equations and \(x^2-x+1>0\), not any nonzero third amplitude.

The degree-five multiplier \(\chi\) of the error of \(p_5\) is now the quadratic interpolating \(-Ip_5(s)/B_s\) at the **three exterior** labels \(s=1,x,u\), with ratios \(-L(1),-L(x),N\). The carrier \(y\) is not used. Likewise the fourth commutator polynomial has roots \(1,x\) and value \(-\delta^2\beta_{14}p_4(u)\) at the actual fourth. Thus the fifth equations (2)–(5) of the [direct raw16 elimination](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-nonzero-fifth-direct-exclusion/README.md) hold with this \(\chi\) and
\[
                      c(X)\coloneqq\delta^2u(u-y)(X-1)(X-x)/N .
                                                                    \tag{2}
\]
For the third commutator, the only strict \(p_3\) predecessor inputs at the fifth are still actual \(y,u\). Their normalized advances are zero and \(\omega p_4(u)\) on the \(p_3\) input, respectively, so its true fifth read is unchanged. These are still equations on the actual lower triangular matrix, not on an exterior-only replacement.

## 2. The eliminated square does not discard the zero third-amplitude fibre

Use \(D=X-y-(1+\omega)\alpha\), \(G=(1+\omega)\mu Xp_4\), \(W=G-DL\) and \(M,Q\) from the same elimination with (2) and the new \(\chi\). The cleared earlier quadratic expression can be constructed from
\[
  \frac{N(X-u-\delta)(X-y)G(X)/(X-x)+\delta^2(1+\omega)u(u-y)(X-1)W(X)}
       {X^2(X-1)(X-u)} .                                           \tag{3}
\]
All divisions displayed in (3) are exact **monic polynomial** divisions. The guarded primitive numerator of (3) has an additional parameter factor \(5x^2-14x+5\). Divide that factor out as a symbolic polynomial in the coefficient ring and call the normalized remaining polynomial \(K_*\), of \((v,\omega,x)\)-degrees \((2,4,10)\).

This is **not** a division by the actual value of \(5x^2-14x+5\). Instead, the original eliminated expression
\[
 p_5 M\bigl(D(LM-Q)-GM\bigr)
       -\bigl((Ip_5)M-\chi Q\bigr)\bigl(LM-Q-\omega p_4M\bigr)
\]
after exact monic division by \(X^4(X-1)^2(X-x)^2(X-u)^2\) and guarded coefficient clearing is exactly **\(K_*^2\)**. The removed clock factors are nonzero at the genuine fifth. The only constant-parameter guards come from actual distinct/nonzero early clocks, \(q_2,m,\omega,1+\omega,N\) and the genuine fourth slope; the code checks that their product is coprime to \(5x^2-14x+5\). Thus the true fifth necessarily has \(K_*(v)=0\), even when \(B_y=0\).

The same exact divisibility as in the earlier chart gives \(K_* \mid (Ip_5)M-\chi Q\) and \(K_* \mid D Ip_5+\chi W\) after clearing guarded denominators. If \(\epsilon\ne0\) then \(M(v)=Q(v)=0\), and \(D(v)p_5(v)=\chi(v)(L(v)+B_v-\omega p_4(v))\). The \(\chi(v)=0\) alternative forces \(D(v)=0\); \(D(u)\ne0\) makes its root genuinely affine. Substituting that affine root in the four necessary polynomials \(K_*,M,Q/X^3,\chi\) gives **unit joint primitive gcd**, so this case is already impossible. Otherwise the true recovered diagonal satisfies
\[
          \epsilon p_5(v)=\mathcal E(v),\qquad
          \mathcal E\coloneqq Ip_5+D p_5-\chi(L-\omega p_4).
                                                                    \tag{4}
\]

## 3. Every candidate with a nonzero fifth diagonal is excluded

Let \(K,m_*,q_*\) be the cleared guarded primitive numerators of \(K_*,M,Q/X^3\). Their three padded pairwise resultants in \(v\) have a single joint guarded primitive gcd \(J_*(x,\omega)\) of bidegree \((18,9)\), **with no additional golden factor**. Let \(r_0+r_1v,s_0+s_1v\) be the guarded primitive pseudo-remainders of \(m_*,q_*\) against \(K\). At an actual common fifth their evaluations are zero by undivided polynomial identities. If either slope is nonzero, homogeneous substitution of its affine root into (4) has numerator exactly divisible by \(J_*\), so \(\mathcal E(v)=0\).

For completeness, [exact arithmetic](checks.py) treats all lowering of degrees; the full factors are in [support.json](support.json).

* The coefficient norms for an identically zero \(K\) have joint degree 14, supported only on \(x^2-x+1\) and \(x^2-3x+1\) after original earlier guards. The former is positive over the reals; in the original latter quadratic field the three coefficients have unit gcd in \(\omega\). Thus no actual earlier bank has identically zero \(K\).
* If the leading quadratic coefficient is zero and the actual fifth exists, \(K\) is linear. On its recovered affine clock the \(m_*,q_*\) conditions and the actual zero leading coefficient project against \(J_*\) to joint degree 58. Apart from the positive factor and the golden quadratic (whose original \(\omega\)-gcd is constant), there is one degree-20 quotient. At its sole original \(\omega\) the fifth is linear and \(\mathcal E\) vanishes there.
* If both pseudo-remainder slopes vanish, both constants vanish too. The four coefficients project against \(J_*\) to joint degree 88. The golden field again has constant \(\omega\)-gcd, two other quadratic fields have only actual guarded \(\omega\) roots, and the degree-six quotient's lone \(\omega\) has a quadratic original fifth gcd, and \(\mathcal E\) vanishes on the whole quadratic. The positive factor again admits no real root.

All the subtractions, pseudo-divisions and padded projections use only already earned guards. Neither a projected leading coefficient nor a projected guard root is treated as an actual nonzero coefficient. This accounts for every candidate and proves that the actual \(\epsilon\) is zero. The actual \(K_*(v)=0\) is also available without the nonzero-\(\epsilon\) assumption.

## Replay

Both modes reconstruct the shifted exterior samples, proof of the squared numerator, direct epsilon recovery and precise original characteristic-zero fibres. Direct checks each padded \(\omega\)-resultant by full-degree integer evaluation and uses Newton interpolation and homogeneous Horner evaluation. The result is a written theorem with exact arithmetic checks, not a Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
