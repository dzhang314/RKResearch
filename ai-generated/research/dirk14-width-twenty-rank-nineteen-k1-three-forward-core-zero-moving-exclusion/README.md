# A three-dimensional forward core is impossible at reverse rank one and zero moving coupling

**Theorem (real, scoped).** In the original ordinary real lower triangular twenty-stage order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), suppose zero ordinary weighted moving coupling and \(\dim U_r=1\). Then \(\dim U_f=3\) is impossible.

The forward geometry and square moments of the fourth-rank-four proof still hold in this case. The grade-three reverse moving numerator is now affine rather than constant. We use the exact polynomial degree count to constrain its only possible zero at a varying pole and construct a uniform polynomial head, including at the actual exceptional origin.

## 1. The genuine fourth reverse cap is saturated

Use original \(C=\operatorname{diag}(\mathbf c)\), \(B=\operatorname{diag}(\mathbf b)\), genuine \(E_j,F_j,M_j=\operatorname{Ann}E_{13-j}\), and grade equal to rooted tree size minus one. By the [one-dimensional reverse core early-gain theorem](../dirk14-width-twenty-rank-nineteen-k1-zero-moving-early-units/README.md), the genuine \(\dim M_4=4\) at zero moving coupling, whether the double gain was the first or second admissible placement. The [actual band theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives
\[
\begin{aligned}
 F_6&=U_f+\mathbf w\mathcal P_2(C),&F_7&=U_f+\mathbf w\mathcal P_3(C),\\
 M_6&=U_r+\boldsymbol\eta\mathcal P_4(C),&
 M_7&=U_r+\boldsymbol\eta\mathcal P_5(C),
\end{aligned}
\]
with lower moving degree caps \(j-4\) and \(j-2\), respectively. In particular the rank-four cap is saturated:
\[
                             M_4=U_r+\boldsymbol\eta\mathcal P_2(C).
\]
It contains both \(U_r\) and the actual \(\boldsymbol\eta\). Thus the local grade-nine transfer in section 1 of the [three-dimensional forward core proof at reverse rank two](../dirk14-width-twenty-rank-nineteen-k2-rank-four-three-forward-core-complete/README.md) holds unchanged: a clock-local \(E_9\) vector kills the genuine \(M_4\), and hence all \(M_7\) from that clock support. It is in \(E_6\); if pure its local weight mass is zero, positive scalar Gram makes it lie in \(F_6\), and locality puts it in \(U_f\). In particular this transfer uses the actual reverse fourth-rank saturation, not merely the orthogonality of a proposed quotient.

Zero coupling gives \(BF_7\subset U_r\), the original seven exact Gauss numerical pools, and the genuine \(L_7(\mathbf c)\in F_7\). The pure ranks are \(f_3=2\), \(f_4=3\) or 4. The invariant-fourth exclusion gives a genuine moving \(\mathbf w\in F_4\), used as the constant numerator head. The lower forward cap is unchanged from the cited proof.

## 2. Earn the same ordinary and exceptional geometry

For clarity, the geometric argument in section 2 of the cited three-forward-core proof is independent of the numerical reverse dimension once the local transfer of §1 is available:
* If \(f_4=4\), its cap is saturated and \(U_f\subset F_4\). Same-clock products (grade eight) transfer by §1 into \(U_f\). Different-clock products are zero, giving a coordinatewise algebra.
* If \(f_4=3\), the true \(K=F_3=F_4\cap U_f\) is an invariant plane and \(F_4=K+\mathbb R\mathbf w\). Same-clock pair and triple products of \(K\) (grades six and nine) transfer into \(U_f\). If the span of \(K\) and its pair products has dimension three, it is all of \(U_f\) and closed under products: multiplication by members of \(K\) preserves this span by the triple products, and by pair products as compositions. Otherwise \(K\) itself is an algebra.

In either full-algebra case the real coordinatewise interpolation argument gives three disjoint clock-local indicators spanning \(U_f\), each with zero ordinary weight sum. If \(U_f\subset F_4\), multiply each by the true raw head; its product is local pure grade eight, hence in \(U_f\) and constant on its mask. In the other full-algebra case, some member of \(K\) is nonzero at each mask, since \(K\) and its pair products span \(U_f\). Multiply its single-clock component by the raw head, a local pure grade-seven product transferring into \(U_f\), to see that the raw head is constant on that mask too. Clear all three by subtracting constants times their indicators (in \(F_6\)). This is the ordinary three-mask geometry.

If just \(K\) is an algebra, its two disjoint actual indicators are in \(F_3\). Their earliest-pivot causal projection has retained scalar base one exterior to the masks and zero at retained mask rows; its scalar moments survive as both indicators have zero ordinary mass, and its operator is lower triangular. Every cubic scalar primitive error after projection is on the constant moving line, including the projection correction from \(AK\subset F_4\). The genuine two-cubic comparison of the cited proof then forces a base-live origin before the second proper base-live label (otherwise the two-cubic determinant contradicts that one-dimensional error); the anchored cubic forces zero head there. This origin is literally an exterior physical row. The Legendre identity at this row with \(L_7(0)\ne0\) shows that the extra pure line of \(U_f/K\) is clock-local at zero; choose its generator \(\mathbf u_0\) nonzero there.

Multiplying either \(K\)-indicator by \(\mathbf u_0\) is local pure grade at most nine, so it transfers by §1 into \(U_f\). Since its support lies on the indicator, it has zero coefficient on \(\mathbf u_0\) (evaluate at the exterior origin), and is a constant multiple of the indicator. Thus clear \(\mathbf u_0\) on both indicators. The same reasoning with the genuine local grade-seven product of the raw head and either indicator clears the head on both. The head stays in \(F_4\) in this geometry because both indicators are grade three. The actual exterior origin identity is
\[
                     \lambda u_{0,i}+S(0)w_i=L_7(0),\qquad \lambda\ne0,       \tag{1}
\]
where \(S\) is the true Legendre moving polynomial of degree at most three. If the exterior origin head is constant it is zero (it was zero at the actual base-live origin), and (1) makes \(\mathbf u_0\) a third scaled indicator, yielding the ordinary geometry. Otherwise keep the exceptional varying origin, with only the two masks removed; do not assume a general grade-ten local transfer.

In both geometries the cleared head is in \(F_6\). Its numerical square is the raw grade-four head's square minus the sum of the squared mask shifts times the actual indicators. Consequently this square lies in \(E_8\), and its next two clock marks lie in \(E_{10}\). In the exceptional geometry the cleared head is genuinely still grade four, and the true product \(\mathbf u_0\odot\mathbf w\in E_{10}\) is paid by \(6+4=10\). These are exactly the square and exceptional-origin budgets needed below.

## 3. Recompute the effective actual moments at reverse rank one

Remove three masks in the ordinary case, or just the two \(K\) masks in the exceptional case. The full coefficient representation \(H(\mathbf c)+\mathbf u+\mathbf w\odot P(\mathbf c)\) of \(E_6\), scalar degree at most six, \(\mathbf u\in U_f\), moving degree at most two, is injective because it spans the actual thirteen-dimensional space with thirteen coefficients. Each mask has a separate indicator trace. Every ordinary exterior local trace is \(1,w\); at the exceptional origin (1) gives that same local span, of rank two owing to variation. Its local reverse annihilators, and the separate mask-sum kernels, all belong to \(U_r\) because every clock-local member of \(M_7\) has zero moving part. Their total dimension is one.

Away from the exceptional origin the genuine exterior relation is \(L_7(c_i)=w_i S(c_i)\). If \(S=0\), all ordinary exterior labels are Gauss. The total local trace rank is then at most \(3+2\cdot7=17\) in the ordinary geometry, or \(2+2+2\cdot7=18\) in the exceptional geometry. Both are strictly below \(20-k=19\). Thus \(S\ne0\).

Take \(G=\gcd(L_7,S)\) monic of degree \(\delta\le3\), \(P_*=L_7/G,S_*=S/G\). At any root \(\xi\) of \(G\) (proper Gauss) the pair of degree-six and degree-two polynomials \((pP_*,-pS_*)\), where \(p\in\mathcal P_{\delta-1}\) selects \(\xi\), yields the actual local \(E_6\) exterior vector \(\epsilon_\xi\) after removing its mask entries and the exceptional origin values. The latter subtraction is legitimate by (1), since \(G(0)\ne0\) and its values are a multiple of the extra pure \(\mathbf u_0\). This vector is nonzero by the genuine coefficient injectivity, and its exterior entries at \(\xi\) are \(P_*(\xi)-S_*(\xi)w_i\). Its ordinary mass is nonzero: vanishing mass would make this support-local vector pure (positive scalar Gram) and an additional invariant line disjoint from all masks and the exceptional \(\mathbf u_0\). Its actual \(\mathbf b\)-weighted product with \(\mathbf w\) is zero by the grade-six plus grade-six pairing. Consequently at any constant exterior pole the common head is zero. All these are literal physical fibres.

Let \(s_p\) count varying poles. The total local trace rank in the ordinary case is three plus the number \(m\) of exterior labels plus \(s_p\); in the exceptional case it is two plus \(m+s_p\) plus one extra rank at the varying origin. Therefore \(m=16-s_p\), and after dropping the constant poles there are
\[
                              n=16-\delta
\]
effective labels. The exceptional origin remains among these labels. Choose the reverse head \(\boldsymbol\eta\) orthogonal to its invariant core. It is zero on masks and constant poles since it annihilates their indicator (or constant nonzero \(\epsilon_\xi\)) and is orthogonal to the local sum-zero subspace. On every effective label define \(\theta_\xi\) by
\[
 \sum_{\mathrm{ext},\,c_i=\xi}\eta_i[H(c_i)+w_iP(c_i)]
       =\theta_\xi(S_*H+P_*P)(\xi).
\]
At an ordinary label or pole this is the actual exterior relation or annihilation of \(\epsilon_\xi\); at the exceptional origin it follows from (1) and \(\eta\cdot\mathbf u_0=0\), dividing by \(G(0)\ne0\). If \(S_*(\xi)\ne0\) use the \(\eta\)-pool divided by this constant; otherwise use the \(\eta w\)-pool divided by the nonzero \(P_*(\xi)\). Some \(\theta\ne0\), else \(\eta\) would kill every local trace and belong to \(U_r\). The numerator span \(S_*\mathcal P_6+P_*\mathcal P_2=\mathcal P_{9-\delta}\) follows from coprimality and dimension; using the genuine \(\eta\mathcal P_5\subset M_7\) gives all moments through \(14-\delta=n-2\). Thus every \(\theta_\xi=\kappa/V'(\xi)\) for the monic hull \(V\) of the effective labels and one nonzero \(\kappa\).

## 4. The affine moving numerator limits denominator and pole ambiguity

Since the actual \(\dim M_3\ge2>\dim U_r\), choose \(\mathbf d=\mathbf u+\boldsymbol\eta Q(\mathbf c)\in M_3\) with \(Q\ne0\), \(\deg Q\le1\). Interpolate \(Z\) at the effective samples
\[
           Z(\xi)=\frac{\sum_{\mathrm{ext},\,c_i=\xi}d_iw_i^2}{\theta_\xi}.
\]
The three genuine square moments give \(\deg Z\le n-4=12-\delta\). At every ordinary off-pole label, the exterior head is constant \(P_*/S_*\), and its local \(\mathbf u\) part kills the scalar constant, giving \(S_*(\xi)Z(\xi)=P_*^2(\xi)Q(\xi)\).

At the exceptional origin this equation follows instead from the genuine grade-ten product \(\mathbf u_0\odot\mathbf w\), whose \(M_3\) pairing is zero. Multiplying (1) by \(d_iw_i\), summing the actual exterior origin entries, and using the \(\theta\)-pairing gives
\[
 0=L_7(0)Q(0)\theta_0 P_*(0)-S(0)\theta_0 Z(0),
\]
hence the same identity after cancellation of \(G(0)\theta_0\ne0\). This does not require \(S(0)\ne0\) or any unearned transfer of the grade-ten product.

The polynomial difference \(S_*Z-P_*^2Q\) has degree at most \(15-2\delta\), but vanishes on at least \(16-s_p-\delta\ge16-2\delta\) off-pole effective labels. Thus it vanishes identically. Coprimality gives
\[
                 Q=S_*T,\qquad Z=P_*^2T,\qquad
                 \deg T\le\delta-2 .
\]
Since \(Q\ne0\), \(\delta=2\) or 3. If \(\delta=2\), \(T\) is a nonzero constant and \(S_*\) has degree at most one. If \(\delta=3\), \(S_*\) is a nonzero constant and \(Q\) has at most one root.

At every exterior fibre, the local \(U_r\) part kills the numerical square \(\mathbf w^{\odot2}\in E_8\): its local annihilator is in the genuine \(U_r\subset M_4=\operatorname{Ann}E_9\). Since this local annihilator is the full kernel of \(1,w\) (with separate mask-sum conditions), the square is affine in \(w\) on the exterior fibre. Thus there are at most two head values there.

When \(\delta=2\), no varying pole can have \(S_*(\xi)=0\). Indeed then \(Q(\xi)=0\), so its actual \(\mathbf d\) restriction equals the local component from \(U_r\), which annihilates the square. Hence \(Z(\xi)=0\), contradicting \(P_*^2(\xi)T\ne0\) since \(L_7\) has simple roots. Constant poles already have zero heads, including those with \(S_*(\xi)=0\).

At a varying pole with \(S_*(\xi)\ne0\) and \(Q(\xi)\ne0\), the two distinct head groups have offsets \(\alpha_1,\alpha_2\) from the formal head \(P_*(\xi)/S_*(\xi)\). The ordinary \(\eta\)-pool is \(\theta_\xi S_*(\xi)\ne0\), the shifted first moment is zero, and hence its shifted square moment is \(-\alpha_1\alpha_2\theta_\xi S_*(\xi)\). The local \(U_r\) component contributes zero to the square, so the identity \(S_*Z=P_*^2Q\) forces this shifted square to be zero. One group is formal. The other group, supporting the nonzero \(\epsilon_\xi\), has nonzero ordinary mass. As \(B\mathbf w\in U_r\), its sums on both head groups are zero (the local annihilation of \(1,w\) and the two distinct values separates them). The nonformal group therefore has head zero.

For \(\delta=2\) this covers all actual varying poles since \(Q=S_*T\) and the varying denominator has just been excluded. For \(\delta=3\), there can be at most one varying pole \(\sigma\) with \(Q(\sigma)=0\); only this proper Gauss label is skipped if it exists. No restriction is necessary on its actual head values. All other retained varying poles have only formal and zero heads, and the constant poles still have zero heads. No nonzero root of a denominator is silently inverted.

## 5. A uniform head including the exceptional origin

Define the actual numerical head
\[
                 \mathbf h=S_*(C)\mathbf w
                      +\frac{\lambda}{G(0)}\mathbf u_0
\]
in the exceptional geometry; omit the last term in the ordinary geometry. Here \(\lambda\) is from (1). Since \(G(0)\ne0\), at every exterior origin row in the exceptional geometry (1) makes \(h_i=P_*(0)\), regardless of the separate raw head there. Thus at every exterior row outside the possible skipped label, \(h_i=P_*(c_i)\) or \(h_i=0\) at a proper Gauss clock. The ordinary exterior off-pole relation gives the former, and the pole analysis gives the two values at pole labels. In either case a retained proper exterior zero of \(\mathbf h\) has \(w_i=0\): the only possible normalized denominator zero occurs at a constant pole when \(\delta=2\), already known to have zero head.

There are at least \(7-\delta\ge4\) non-pole Gauss labels with exterior zero heads. Indeed each has its nonzero numerical Gauss pool outside the masks (each mask has ordinary sum zero, and the exceptional \(\mathbf u_0\) is supported at 0), and the exterior relation there forces zero head. None is the skipped \(\sigma\), which is a pole. Choose the very first physical exterior row with zero uniform head at an unskipped proper clock \(d\), whether weighted or not. All \(F_7\) entries there vanish: the invariant supports are omitted, and the true moving head is zero. Scalar primitives of input degree at most six are exact there.

Use the polynomial \(J=x-d\) if no label is skipped, and \(J=(x-\sigma)(x-d)\) if the varying pole \(\sigma\) is skipped. The scalar polynomial \(P_*J\) has degree at most six: if \(\delta=2\), \(\deg P_*=5\) and no skip is required; if \(\delta=3\), \(\deg P_*=4\) and the mark degree is at most two. The genuine marked primitive \(A(\mathbf h\odot J(\mathbf c))\) is zero at the receiver as well. To check its grade, the raw head was in \(F_4\); the total clock degree from \(S_*J\) is at most two (affine \(S_*\) plus one mark when \(\delta=2\), constant \(S_*\) plus at most two marks when \(\delta=3\)). The clearing shifts of the raw head are single-clock indicators in \(F_6\), and multiplication by \(S_*J\) acts on each by a constant. The added exceptional \(\mathbf u_0\) is a clock-local grade-six pure vector, likewise multiplied by a constant from \(J\). Hence the true marked input belongs to \(F_6\) and its extension to \(F_7\) in both geometries.

At every exterior row preceding or including the receiver, the residual input \((P_*(\mathbf c)-\mathbf h)\odot J(\mathbf c)\) vanishes: retained live values match, every skipped row is killed, and literal firstness means every preceding or current retained zero-head row has label \(d\). At the exceptional origin the uniform value matches. On each mask the residual input is constant, so its total contribution is a multiple of the individual indicator's extension, zero at this receiver. Causality makes all later rows immaterial. Therefore the scalar and marked outputs at the receiver coincide and are zero:
\[
 \int_0^d P_*(x)(x-d)\,dx=0
 \quad\text{or}\quad
 \int_0^d P_*(x)(x-\sigma)(x-d)\,dx=0 .
\]
Up to nonzero scale \(P_*\) is a monic Gauss factor with either five or four distinct roots, and \(\sigma\) if present is a proper Gauss root distinct from \(d\). All 392 unskipped quintic and quartic roles and 1470 skipped quartic roles are exactly nonzero at each of two split primes. Thus neither residual equation can hold over the reals. This contradicts the chosen true nonzero moving numerator in \(M_3\), proving the theorem.

## Exact replay

Both modes check the actual effective-count and polynomial-degree inequalities and all finite factor and target assignments, using successive factor multiplication versus elementary symmetric coefficients and Horner evaluation. The seven real Gauss roots reduce bijectively at the tested split places, and the integration denominators are units, so every such exact integral is nonzero. The three-mask geometry and exceptional-origin rank transfer are inherited only under the actual saturated fourth cap proved here, while the new affine moving numerator and primitive argument are independent of the terminal or complement clock. This is a scoped real exclusion, not an unrestricted new stage bound or a whole-tableau Lean proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
