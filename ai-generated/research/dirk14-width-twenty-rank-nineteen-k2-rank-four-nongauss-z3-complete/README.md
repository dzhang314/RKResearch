# The remaining three-dimensional forward core excludes a weighted non-Gauss complement

**Theorem (real, scoped).** In the original ordinary real lower triangular 20-stage Runge–Kutta order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\), assume zero ordinary weighted moving coupling, \(\dim U_r=2\), and \(\dim M_4=4\). After projecting just the true \(M_2\) line, suppose the complementary local clock is non-Gauss and has a genuinely nonzero retained ordinary weight. Then \(\dim U_f=3\) is impossible. Combined with the two-receiver and invariant-cubic exclusions, this excludes **every** genuinely retained weighted non-Gauss complement in this rank-four, zero-coupling, \(k=2\) cell. Gaussian complements and complements with zero retained weight, nonzero coupling, other ranks and unrestricted width twenty are not excluded.

The key new point is a local transfer from pure grade ten back to pure grade six, supplied by the raw non-Gaussian weight block. It makes the entire three-dimensional forward core an algebra of three indicators. The same non-Gaussian block then spends a reverse direction away from every denominator pole, which is exactly the charge needed for the cubic square obstruction.

## 1. A pure one-clock grade-ten vector is already in \(F_6\)

Use original forward clock \(C\), \(B=\operatorname{diag}(\mathbf b)\), and the actual spaces \(E_j,F_j,M_j=\operatorname{Ann}E_{13-j}\); grade is rooted tree size minus one. Write \(\beta\) for the original terminal clock and \(s_0\) for the original complementary clock. As in the [rank-four finite-complement theorem](../dirk14-width-twenty-rank-nineteen-k2-rank-four-nongauss-complement-finite/README.md), the prior exclusion of \(U_r\subset M_3\) and the true rank-two moving cap give \(\dim M_3=2\), the clock-local \(M_2=\mathbb R\mathbf q\subset U_r\), and
\[
                    M_3=\mathbb R\mathbf q+\mathbb R\boldsymbol\eta_*,
       \qquad \boldsymbol\eta_*\equiv\lambda\boldsymbol\eta\pmod {U_r},
       \quad\lambda\ne0 .
\]
Here \(M_6=U_r+\boldsymbol\eta\mathcal P_3(C)\), \(M_7=U_r+\boldsymbol\eta\mathcal P_4(C)\), and the degree cap on the genuine \(M_3\) moving numerator is zero. These statements were earned without any assumption on the location of the extra local clock. The original raw weight block \(\mathbf b_{s_0}\) at \(s_0\) belongs to \(U_r\) because \(B L_7(\mathbf c)\in U_r\) at zero coupling and \(L_7(s_0)\ne0\). Its nonzero retained weight means it is not a multiple of \(\mathbf q\); hence \(\mathbf q,\mathbf b_{s_0}\) span \(U_r\), whether their clocks coincide or differ.

Let \(\mathbf v\) be a stage vector of a genuine pure rooted expression of grade at most ten, supported on one clock \(\tau\). It annihilates \(M_3\) since it belongs to \(E_{10}\), and it also pairs to zero with \(\mathbf b_{s_0}\): if \(\tau\ne s_0\) this is due to its support, otherwise it follows from its true pure output \(\mathbf b^{\mathsf T}\mathbf v=0\). Thus \(\mathbf v\) annihilates all of \(U_r\) and \(\boldsymbol\eta\). Being clock-local, it annihilates every \(\boldsymbol\eta P(C)\), so it belongs to \(E_6=\operatorname{Ann}M_7\). Its genuine scalar profile in \(E_6\) is zero: all tests against \(b\mathcal P_6(C)\) vanish by its one-clock support and zero weight mass, and the exact positive degree-six scalar Gram forces its scalar polynomial to be zero. Thus \(\mathbf v\in F_6\), and its one-clock support puts it in \(U_f\). This proves the transfer for every clock, not just \(s_0\). It applies in particular to pure local vectors of grades eight and nine. No grade-eleven-or-twelve transfer is claimed.

## 2. The three invariant indicators and the true square moments

Assume \(z=\dim U_f=3\). The [genuine forward bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) are
\[
                      F_6=U_f+\mathbf w\mathcal P_2(C),\qquad
                      F_7=U_f+\mathbf w\mathcal P_3(C).
\]
The caps on \(F_j\) have moving degree at most \(j-4\). In particular \(F_3\subset U_f\), \(f_3=2\). The actual \(F_4\) cannot be \(U_f\) by the [invariant fourth exclusion](../dirk14-width-twenty-forward-invariant-fourth-exclusion/README.md). Thus in either possible fourth rank there is a genuine \(\mathbf w\in F_4\) with nonzero constant moving coefficient; it can serve as the head in the actual forward bands.

If \(f_5=5\), the grade-five cap \(U_f+\mathbf w\mathcal P_1(C)\) is saturated, so \(U_f\subset F_5\). Its clock-local components are therefore genuine grade-five pure vectors. Products of two components at the same clock are local pure grade-ten vectors and, by §1, belong to \(U_f\). Components at different clocks have zero product. Thus \(U_f\) is a coordinatewise algebra.

Suppose instead that \(f_5=4\), so \(f_4=3\). Then
\[
                     K\coloneqq F_3=F_4\cap U_f,\qquad
                     F_4=K+\mathbb R\mathbf w .
\]
The inclusion \(C F_3\subset F_4\), together with \(F_3\subset U_f\), makes \(K\) an actual invariant plane. Products of two or three of its vectors decompose into same-clock pure products of grades at most six or nine because all local components are in \(K=F_3\). By §1 they belong to \(U_f\). If the span of \(K\) and its pairwise products has dimension three, it equals \(U_f\); multiplication by any member of \(K\) preserves \(U_f\), since it takes those generators to pairwise or triple products. Multiplication by any generator of the form \(\mathbf u\odot\mathbf v\), \(\mathbf u,\mathbf v\in K\), is the composition of two such multiplication maps and also preserves \(U_f\). Hence \(U_f\) is an algebra in this case too.

It remains to consider \(K\) itself an algebra, with \(U_f/K\) an extra invariant line. A real finite-dimensional coordinatewise subalgebra of the stage coordinates has a basis of disjoint indicators. Indeed partition its nonzero support according to equal evaluations of all its vectors, take a generic member with distinct nonzero values on these classes, and use its positive powers and interpolation vanishing at zero to obtain the indicators. The dimension of the algebra is the number of those classes, and \(C\)-invariance makes each class clock-local. Thus in the present case \(K\) has two literal pure indicators. Choose a remaining local generator \(\mathbf u_\tau\in U_f\setminus K\), supported at a single clock \(\tau\), using diagonal spectral projection.

Project \(K=F_3\) causally using the first physical pivot of each indicator, in original forward order. The retained scalar base \(\pi_f\mathbf1\) is exactly one on exterior rows and zero on retained mask rows. The retained operator \(\pi_f A E_f\) is lower triangular, with exact scalar quadrature for the functional \(\mathbf b^{\mathsf T}E_f\), since the removed components belong to the pure space \(K\). All scalar cubic primitive errors project to the constant line \(\mathbb R\pi_f\mathbf w\), including the actual correction using \(A K\subset F_4\). The [standard two-cubic comparison](../dirk14-width-twenty-forward-invariant-fourth-exclusion/README.md#2-choose-the-first-two-base-live-proper-rows-not-the-first-two-clock-occurrences) therefore forces a base-live origin before the second distinct proper base-live witness: without one, the primitive determinant on \((x-a)(x-b)\mathcal P_1\) is \(a^2b^2(a-b)^3/24\ne0\), inconsistent with the rank-one error. At that actual origin the anchored input \(x(x-a)(x-b)\) forces the head zero, since its two proper primitive values \(a^3(2b-a)/12,b^3(2a-b)/12\) cannot both vanish. The two proper witnesses exist by exact scalar moments. The head-zero origin is genuinely exterior to \(K\) because its retained base is nonzero. Thus \(w_o=0\) there, and the actual Legendre identity \(L_7(\mathbf c)=\mathbf u+\mathbf w\odot S(\mathbf c)\), \(\mathbf u\in U_f\), gives \(u_o=L_7(0)\ne0\). With \(K\) zero there, the extra \(U_f/K\) line must be at \(\tau=0\), and \(u_{0,o}\ne0\).

Clear \(\mathbf u_0\) on the two \(K\)-indicators by their products: for each such indicator \(\chi\), the true \(\chi\odot\mathbf u_0\) is a local pure grade-at-most-nine vector and hence in \(U_f\). Its support is contained in \(\chi\), so its \(u_0\) coefficient is zero (evaluate at the exterior origin \(o\)), and its other indicator coefficient is zero. It is a constant multiple of \(\chi\). Subtracting these constants times the masks puts \(\mathbf u_0\) wholly outside their supports, without changing its nonzero entry at \(o\). Next \(\mathbf u_0\odot\mathbf w\) is genuine pure local grade ten and in \(U_f\). Its support is contained in the extra exterior support, hence it is a scalar multiple of \(\mathbf u_0\). Since \(w_o=0\) and \(u_{0,o}\ne0\), that scalar is zero. Thus \(\mathbf w\) vanishes on the entire support of \(\mathbf u_0\). The true \(L_7(0)\) identity on these rows now forces all nonzero \(\mathbf u_0\) values constant: the coefficient of \(\mathbf u_0\) in its invariant part is nonzero by the evaluation at \(o\). The extra line is therefore a third actual pure indicator also in this case.

In all cases \(U_f\) has three disjoint genuine clock-local indicators spanning it. They have zero ordinary weight sum separately by purity, not necessarily zero individual weights. For each indicator \(\chi\), the product \(\chi\odot\mathbf w\), of actual pure grade at most \(6+4=10\), is local and belongs to \(U_f\) by §1, hence is a constant multiple \(a_\chi\chi\). Clear \(\mathbf w\) on all three masks by these constant shifts. The true forward bands are unchanged. The cleared head need not itself belong to \(F_4\), but its **square** is a true grade-eight vector: its numeric square equals the genuine raw grade-four head square minus \(\sum_\chi a_\chi^2\chi\). Every indicator is in \(F_6\subset E_8\). Thus for the cleared head all three numerical square tests
\[
                       \mathbf w^{\odot2}\odot\mathbf c^{\odot j}\in E_{10},
                       \qquad 0\le j\le2
\]
are genuinely paid, by up to two extra clock marks. We do not assume a cleared head still has grade four.

## 3. Pole counts in the actual three-indicator geometry

Let exterior mean outside the three mask supports. The kernel of restriction of \(E_6\) to the exterior is the three indicator lines: all true \(E_6\) entries on a mask are constant. Hence its exterior trace \(\mathcal P_6+\mathbf w\mathcal P_2\) has rank ten and its ten-dimensional polynomial coefficient representation is injective. The exterior Legendre relation is \(L_7(c_i)=w_i S(c_i)\), \(\deg S\le3\). If \(S=0\), all exterior clocks would be Gaussian. Every Gauss label is present exterior since the mask ordinary weight sums are zero and all seven original Gauss pools are nonzero. The total local \(E_6\) rank would be \(3+7+t\), \(t\le7\) varying exterior Gaussian fibres, giving \(\dim U_r=20-(10+t)\ge3\), contradiction. Thus \(S\ne0\).

The [true pole and clean-axis calculation](../dirk14-width-twenty-unmarked-zero-moving-cubic-locality-low-rank/README.md#1-actual-pole-profiles-and-the-weighted-clean-axis-budget) applies now with the earned actual exterior geometry. For clarity, set \(G=\gcd(L_7,S)\) monic, \(\delta=\deg G\le3\), \(P_*=L_7/G,S_*=S/G\). At each root \(\xi\) of \(G\), the interpolation polynomial of degree at most \(\delta-1\) selecting that root gives the legitimate degree-six pair of scalar/head polynomials \((pP_*,-pS_*)\) of degrees at most six and two. After subtracting its mask values it gives a nonzero literal exterior local profile \(\epsilon_\xi\in E_6\) with values \(P_*(\xi)-S_*(\xi)w_i\) on that label; nonzeroness follows by trace injectivity. Its ordinary mass is nonzero, else its pure profile would follow from scalar Gram and give a fourth independent local invariant pure line. The actual weighted pairing \(\mathbf b^{\mathsf T}(\mathbf w\odot\epsilon_\xi)=0\) implies a constant-head pole has head zero.

On each clock the local reverse kernels are exactly the exterior kernels on \(1,w\), separately from the three mask-sum kernels, since every one-clock annihilator in \(M_7\) is in \(U_r\). A good pole has two distinct exterior physical heads, neither the formal value \(P_*/S_*\) when \(S_*\ne0\), and no third exterior row there. Each other pole either contributes a reverse local dimension (a repeated constant fibre or varying fibre with at least three rows) or yields a literal weighted coordinate axis in \(E_6\) (singleton or formal two-head case, via the nonzero supported \(\epsilon_\xi\) and its ordinary mass). There is at most one such weighted clean axis globally: at its Gauss clock it has the scalar profile proportional to the Gauss cardinal. A second at the same clock is incompatible with that profile, or at another clock its actual later-to-earlier primitive would be strictly nonzero by the checked 42 Gaussian cardinal roles, contrary to forward triangularity. This uses the genuine grade-six/seven pairing and ordinary Gaussian pool, not terminal normalization or individual mask signs.

Here the **given non-Gaussian raw weight block** already spans a nonzero local direction of \(U_r\) at \(s_0\), which is away from every pole; whether it is on mask or exterior rows does not change its clock. At most one local reverse dimension remains available at the Gauss poles. Including the one possible clean axis there are therefore at most two bad poles. This uses no assumption on the terminal clock.

Write \(s_p\) for the number of varying poles. The number of exterior labels is \(17-k-s_p=15-s_p\) by the local trace rank, since the three indicators supply three independent local dimensions even if they share a label. Omitting the constant poles leaves \(n=15-\delta\) effective labels. Choose the actual reverse head \(\boldsymbol\eta\) orthogonal to \(U_r\). Its entries are zero on masks and constant poles by local sum-zero orthogonality and annihilation of the indicators or the constant nonzero \(\epsilon_\xi\). At each effective label \(\xi\) the actual relation
\[
        \sum_{\mathrm{ext},\,c_i=\xi}\eta_i[H(c_i)+w_i Q(c_i)]
                   =\theta_\xi[S_*H+P_*Q](\xi)
\]
defines the scalar \(\theta_\xi\) by dividing the actual \(\eta\)-pool by \(S_*(\xi)\) when that is nonzero, and the \(\eta w\)-pool by \(P_*(\xi)\) otherwise. Consistency is the literal Legendre relation or \(\eta\)-annihilation of \(\epsilon_\xi\). Some \(\theta\ne0\), or \(\eta\) itself would kill all local \(1,w\) and mask traces and lie in \(U_r\). The numerator space \(S_*\mathcal P_6+P_*\mathcal P_2\) is \(\mathcal P_{9-\delta}\) by coprimality and dimension, with intersection \(S_*P_*\mathcal P_{\delta-1}\). The true \(\eta\mathcal P_4\subset M_7\) thus gives all the moments of \(\theta\) through \(13-\delta=n-2\). If \(V\) is the hull of the \(n\) effective labels, Vandermonde uniqueness gives \(\theta_\xi=\lambda/V'(\xi)\), \(\lambda\ne0\), at each label.

## 4. The cubic adjoint has no moving part

For \(\mathbf d\in M_3\), write \(\mathbf d=\mathbf u+\boldsymbol\eta Q\) with \(Q\) constant by the true reverse cap. At effective labels interpolate the actual numbers
\[
                        Z(\xi)=\frac{\sum_{\mathrm{ext},\,c_i=\xi}d_iw_i^2}{\theta_\xi}.
\]
All three genuinely paid square moments \(j=0,1,2\) from §2 vanish against \(\mathbf d\in\operatorname{Ann}E_{10}\); masks and constant poles contribute zero. The barycentric leading coefficient test gives \(\deg Z\le n-4=11-\delta\). Off-pole labels have \(w=P_*/S_*\) on the exterior and the local \(U_r\) component kills constants there, giving
\[
                              S_*Z=P_*^2Q
\]
at each off-pole label. There are \(15-s_p-\delta\ge15-2\delta\) such labels, more than the degree bound \(14-2\delta\) on both polynomials. The displayed equality therefore holds globally. If \(Q\ne0\), coprimality forces \(S_*\) constant, and \(\deg P_*^2=14-2\delta\le11-\delta\) requires \(\delta\ge3\). Hence \(\delta=3\).

With at most two bad poles one of those three genuine roots is a good simple pole. Its two nonzero actual head offsets \(\alpha_1,\alpha_2\) from \(P_*/S_*\) have zero shifted first \(\eta\)-moment by \(\epsilon_\xi\)-annihilation, and shifted square moment \(-\alpha_1\alpha_2\theta_\xi S_*(\xi)\ne0\) by the quadratic equation of the two offsets. There is no local exterior \(U_r\) contribution because the two distinct heads already have rank two. Multiplying this square moment by the nonzero \(Q\) contradicts the global square identity. Thus \(Q=0\) for every \(\mathbf d\in M_3\), so \(M_3\subset U_r\), contradicting the [already verified zero-coupling third-space exclusion](../dirk14-width-twenty-rank-nineteen-k2-third-contains-core-gaussian-exclusion/README.md).

The claimed non-Gauss closure follows. For completeness, the forward core cap is three. The dimensions zero and one, and dimension two with nonzero invariant weighted map, were excluded for this same rank-four non-Gauss premise by the [two exterior receivers](../dirk14-width-twenty-rank-nineteen-k2-rank-four-nongauss-two-receivers-exclusion/README.md). In dimension two with zero invariant weighted map, the nonzero complementary weighted calibrator makes the degree-three cap's kernel exactly \(U_f\), hence \(F_3=U_f\); the [invariant cubic exclusion](../dirk14-width-twenty-rank-nineteen-k2-zero-moving-invariant-forward-cubic-exclusion/README.md) covers it. No inference from this exhaustion to a Gaussian or retained-zero-weight complement is made.

## Replay

Both paths recheck the 42 ordered Gaussian cardinal guards and all \((\delta,s_p)\) degree/charge cases. The new local pure grade-ten transfer, algebra generation, genuine indicator clearance and off-pole charge are the written arguments above, not an assumed transfer of the original terminal-one proof. No whole-tableau Lean verification or new unrestricted stage lower bound is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
