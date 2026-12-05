# An invariant forward cubic space of rank two is impossible at zero coupling

**Theorem (real, scoped).** In the original ordinary real lower triangular 20-stage Runge–Kutta order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), assume zero ordinary weighted moving coupling, \(\dim U_r=2\), and \(\dim U_f=2\). Then \(F_3=U_f\) is impossible. In particular this excludes the \(z_f=2,\mu|_{U_f}=0\) case of a genuinely retained weighted non-Gauss complement in the rank-four fourth space: there the \(F_3\) cap has dimension three, its true projected weighted image is zero, and the nonzero complementary weighted map makes \(F_3=U_f\). No claim is made for a three-dimensional forward core or arbitrary other cubic spaces.

The aim is to prove \(M_3\subset U_r\), contradicting the [already verified zero-coupling third-space exclusion](../dirk14-width-twenty-rank-nineteen-k2-third-contains-core-gaussian-exclusion/README.md). We need no terminal charge, terminal clock, or vanishing second reflected defect for this step. Only the square moments of actual forward vectors and the literal local fibre ranks are used.

## 1. The invariant cubic space gives two genuine disjoint indicators

Use original forward clock \(C\), weighted multiplication \(B=\operatorname{diag}(\mathbf b)\), true stage spaces \(E_j,F_j\), and \(M_j=\operatorname{Ann}E_{13-j}\), with grade equal to rooted tree size minus one. The [actual forward and reverse bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) are
\[
 F_6=U_f+\mathbf w\mathcal P_3(C),\quad F_7=U_f+\mathbf w\mathcal P_4(C),\qquad
 M_6=U_r+\boldsymbol\eta\mathcal P_3(C),\quad M_7=U_r+\boldsymbol\eta\mathcal P_4(C).
\]
Both head quotients have at least six effective clock labels, and the grade-\(j\) forward and reverse moving numerator caps are \(j-3\) for \(j\le6\). Choose orthogonal representatives modulo the invariant cores on each clock fibre whenever applying these caps. The pure ranks include \(f_3=2\), \(f_4=3\) or \(4\), \(f_5=4\) or \(5\), and the true \(L_7(\mathbf c)\in F_7\). Zero coupling gives \(BF_7\subset U_r\) and the original scalar pools are exactly the seven Gauss rule.

Since \(U_f=F_3\), the product of any two of its vectors belongs to \(F_6\). Its support is on at most two numerical clocks, because the entire invariant core \(U_f\) of dimension two splits into at most two nonzero clock components. Any moving part in this product would have a polynomial of degree at most three vanishing on at least four effective head labels. Thus it lies in \(U_f\). This makes \(U_f\) a coordinatewise subalgebra of the real finite-dimensional coordinate space.

Partition its nonzero support into classes by equality of evaluation on **all** vectors of \(U_f\). Over the reals choose one vector with distinct nonzero values on those classes, avoiding finitely many proper linear hyperplanes. Its positive powers lie in \(U_f\); interpolation on these values together with zero gives the class indicators as polynomials with zero constant term. The class indicators form a basis, so there are exactly two nonempty disjoint classes, with true pure indicators \(\boldsymbol\chi,\boldsymbol\psi\in F_3\). Each class has a single clock by invariance under \(C\). Their numerical clocks may coincide. This conclusion does not make their individual raw weights zero; each mask's ordinary weight sum is zero by purity.

## 2. Clearance and the genuinely available square moments

If \(f_4=4\), the true grade-four cap gives \(F_4=U_f+\mathbf w\mathcal P_1(C)\), so both \(\mathbf w,C\mathbf w\) are genuine grade-four vectors. The product of either mask indicator with \(\mathbf w\) is clock-local in \(F_7\) and is in \(U_f\): a grade-four moving numerator cannot vanish on the other five effective labels. It is then a constant multiple of that mask indicator. Subtracting these constants times the indicators clears \(\mathbf w\) on both masks without altering the true bands or grade-four membership.

If \(f_4=3\), the genuine cap gives \(F_4=U_f+\mathbb R(\mathbf w\odot L(\mathbf c))\) for a nonzero affine polynomial \(L\) (possibly constant). Project \(U_f=F_3\) causally in actual forward chronology by earliest same-clock pivots. Since the basis consists of disjoint indicators, the projected ordinary base \(\pi_f\mathbf1\) is zero on retained mask rows and one at every exterior row. The retained operator \(\pi_f A E_f\) is lower triangular, the scalar functional is \(\mathbf b^{\mathsf T}E_f\), and all scalar moments survive, since the removed parts belong to the pure space \(U_f\). The projected scalar primitive error for every cubic lies in the constant line \(\mathbb R\pi_f(\mathbf w\odot L(\mathbf c))\): the original error and its projection correction using \(AU_f=AF_3\subset F_4\) both have that image.

There are two distinct nonzero base-live clock labels by the positive scalar square test. If no base-live origin precedes the second, the usual two-cubic determinant from the [forward invariant-fourth exclusion](../dirk14-width-twenty-forward-invariant-fourth-exclusion/README.md#2-choose-the-first-two-base-live-proper-rows-not-the-first-two-clock-occurrences) contradicts the rank-one cubic error budget: the inputs in \((x-a)(x-b)\mathcal P_1\) vanish through the two actual witnesses and their primitive evaluation determinant \(a^2b^2(a-b)^3/24\) is nonzero. Thus there is an actual base-live origin, necessarily an exterior physical row. At this row the anchored single cubic \(x(x-a)(x-b)\), zero on the whole prefix through the second witness, forces its head there to be zero; otherwise the constant error multiplier would vanish, requiring both distinct proper primitive values to be zero. These are \(a^3(2b-a)/12,b^3(2a-b)/12\), not both zero for distinct nonzero \(a,b\).

On the exterior write \(L_7(\mathbf c)=\mathbf w\odot S(\mathbf c)\), \(\deg S\le4\), from the original grade-seven Legendre identity. At that exterior origin \(L_7(0)\ne0\), so \(w_i\ne0\) and \(S(0)\ne0\). The preceding head-zero conclusion gives \(L(0)=0\). Thus \(L(x)\) is a nonzero multiple of \(x\), and \(C\mathbf w\in F_4\). We can also clear \(\mathbf w\): on each nonzero-clock mask the clock-local genuine grade-seven product of its indicator with \(C\mathbf w\) lies in \(U_f\), forcing \(\mathbf w\) constant there. At a zero-clock mask, the true full Legendre identity gives \(L_7(0)=u_i+S(0)w_i\), with \(\mathbf u\in U_f\) constant on that mask. Since \(S(0)\ne0\), this too makes \(\mathbf w\) constant. Clear both by subtracting pure indicators. All the earned memberships persist because \(U_f\) is invariant and lies in \(F_3\).

With this clearance, the following genuine square tests belong to \(E_{10}\):
* if \(f_4=4\), \(\mathbf w^{\odot2}\odot\mathbf c^{\odot j}\) for \(j=0,\ldots,4\), using the two grade-four vectors \(\mathbf w,C\mathbf w\) and up to two further clock marks;
* if \(f_4=3,f_5=5\), the same tests: now the grade-five cap is saturated and \(\mathbf w\in F_5,C\mathbf w\in F_4\). The first square costs ten, the mixed square costs nine, and \((C\mathbf w)^{\odot2}\) costs eight, allowing marks up to \(j=4\);
* if \(f_4=3,f_5=4\), the tests for \(j=1,\ldots,4\), without asserting the test at \(j=0\). In this case \(\mathbf w\in F_6\), so \(\mathbf w\odot C\mathbf w\) costs ten; the square of \(C\mathbf w\) and its two marks cover the remaining exponents.

In the last arrangement the already proved \(S(0)\ne0\) will replace the missing exponent.

## 3. The actual poles and their barycentric moments

Let exterior mean the rows outside the two disjoint masks. All \(E_6\) vectors are constant on each mask (clock constant, cleared head zero, invariant coordinates constant). Hence the kernel of restriction to the exterior is exactly the two indicator lines. The genuine exterior trace \(\mathcal P_6+\mathbf w\mathcal P_3\) thus has rank eleven, equal to its coefficient dimension; the representation by these two polynomial parts is injective. The exterior relation is \(L_7(c_i)=w_i S(c_i)\). If \(S=0\), every exterior label is Gauss. All seven labels are present there since the two pure masks each have weight sum zero and every Gauss numerical pool is nonzero. The total local trace rank of \(E_6\) would be \(2+7+t\), \(t\le7\) counting varying exterior Gauss fibres (the mask coordinates provide their two separate dimensions even at a shared clock). Because every one-clock member of \(M_7\) belongs to \(U_r\), its invariant dimension would be \(20-(9+t)\ge4\), contradiction. So \(S\ne0\) also in the rank-four pure case.

Use the [two-mask pole calculation](../dirk14-width-twenty-two-mask-forward-two-zero-moving-exclusion/README.md#1-effective-labels-and-actual-pole-costs), with its hypotheses earned in the current rank window as follows. Let \(G=\gcd(L_7,S)\) monic of degree \(\delta\le4\), \(P_*=L_7/G\), \(S_*=S/G\). Each root \(\xi\) of \(G\) is a proper Gauss root. Using a scalar polynomial of degree at most \(\delta-1\) selecting \(\xi\) among those roots, the pair of scalar/head polynomials \((P_*p,-S_*p)\) has degrees at most six and three. Removing its constant mask entries gives a literal \(E_6\) vector \(\epsilon_\xi\) supported on the exterior portion of label \(\xi\), with entries \(P_*(\xi)-S_*(\xi)w_i\). It is nonzero by the injective trace. In particular all roots of \(G\) really occur at exterior stages, and every exterior zero of \(S\) is a root of \(G\).

Its ordinary weight mass is nonzero: if that mass vanished, all its scalar tests against \(b\mathcal P_6\) would vanish since it is local. The positive degree-six scalar Gram would make it pure, adding a third invariant direction disjoint from the masks. Also \(b^{\mathsf T}(\epsilon_\xi\odot\mathbf w)=0\) by the genuine grade-six plus grade-six pairing. Thus if exterior heads are constant at a pole their common value is zero.

On each exterior fibre the local reverse kernel is precisely the annihilator of \(1,w\), separately from the two mask-sum constraints. This follows from the restriction of the actual \(E_6\) band; a local full annihilator belongs to \(M_7\) and hence \(U_r\). A **good pole** has exactly two exterior rows with distinct heads, neither equal to \(P_*(\xi)/S_*(\xi)\) if \(S_*(\xi)\ne0\). A bad pole either consumes a local reverse dimension (a repeated constant fibre, or a varying fibre of three or more rows), or produces a literal weighted coordinate axis in \(E_6\) (a singleton pole, or a varying two-row simple pole with one formal head, since then the nonzero \(\epsilon_\xi\) is supported on one weighted row). There is at most one such weighted coordinate axis by the [true clean-axis argument](../dirk14-width-twenty-unmarked-zero-moving-cubic-locality-low-rank/README.md#1-actual-pole-profiles-and-the-weighted-clean-axis-budget): its clock is Gauss, its scalar profile is proportional to the Gaussian cardinal, and the integral of the later weighted axis's cardinal at the earlier axis is nonzero at all 42 distinct roles, contradicting actual triangularity. Two axes at a repeated clock similarly contradict their scalar profiles. Only the actual degree-six/seven pairings and the real Gauss rule are used in that argument, and the exact cardinal checks are replayed here. There are therefore at most \(k+1=3\) bad poles for \(k=\dim U_r=2\); no terminal off-pole refinement is required.

Write \(s_p\) for the number of varying poles. The total local trace rank of \(E_6\) is \(20-k\), equal to two mask dimensions plus the number of exterior labels plus \(s_p\). Hence there are \(18-k-s_p\) exterior labels and
\[
                         n=18-k-\delta=16-\delta
\]
effective labels after dropping the constant poles. Choose the actual reverse head \(\boldsymbol\eta\) orthogonal to the invariant core. It is zero on the masks and on constant poles: it annihilates each indicator or constant nonzero \(\epsilon_\xi\), and orthogonality to the local sum-zero vectors forces its entries there constant. At each other label \(\xi\), the actual relation
\[
 \sum_{\text{exterior},\,c_i=\xi}\eta_i[H(c_i)+w_i Q(c_i)]
       =\theta_\xi [S_* H+P_* Q](\xi)
\]
defines \(\theta_\xi\); if \(S_*(\xi)\ne0\) use its ordinary \(\eta\)-pool, otherwise its \(\eta w\)-pool divided by \(P_*(\xi)\ne0\). Consistency follows from the literal relation or \(\epsilon_\xi\)-annihilation. Some \(\theta_\xi\ne0\), since otherwise \(\eta\) would kill the local \(1,w\) and mask constraints everywhere and belong to \(U_r\). The numerator space \(S_*\mathcal P_6+P_*\mathcal P_3=\mathcal P_{10-\delta}\) by coprimality and dimension (intersection \(S_*P_*\mathcal P_{\delta-1}\)). Genuine \(\eta\mathcal P_4\subset M_7\) annihilates \(E_6\), so all moments of \(\theta\) through \(14-\delta=n-2\) vanish. For the monic hull \(V\) of the \(n\) effective labels this implies \(\theta_\xi=\lambda/V'(\xi)\) with \(\lambda\ne0\) by Vandermonde uniqueness: every effective coefficient is nonzero.

## 4. The true grade-three moving constant must vanish

For an actual covector \(\mathbf d\in M_3\), its genuine moving numerator \(Q\) is constant by the reverse rank-two cap. Write \(\mathbf d=\mathbf u+\boldsymbol\eta Q\), \(\mathbf u\in U_r\). At each effective label form the number
\[
                       Z_\xi=\frac{\sum_{\mathrm{ext},\,c_i=\xi}d_iw_i^2}{\theta_\xi}.
\]
Zero heads at constant poles and cleared masks mean none of these omitted rows contributes to the square moments. At each off-pole label all exterior \(w_i=P_*(\xi)/S_*(\xi)\), and \(U_r\) kills the exterior constant, so \(S_*(\xi) Z_\xi=P_*^2(\xi)Q\). There are \(18-k-s_p-\delta\ge16-2\delta\) off-pole effective labels.

In the first two square arrangements of §2, interpolate \(Z\) at all \(n\) effective samples. The five genuine moments for \(j=0,\ldots,4\) and the barycentric coefficients give \(\deg Z\le n-6=10-\delta\) by vanishing of the successive top coefficients. Thus \(S_*Z-P_*^2Q\) has degree at most \(14-2\delta\), smaller than the number of off-pole roots, and vanishes identically. If \(Q\ne0\), coprimality forces \(S_*\) constant, and the degree \(14-2\delta\) of \(P_*^2\) compared to the cap \(10-\delta\) forces \(\delta\ge4\).

In the third arrangement interpolate instead \(Z_x\) at the samples \(\xi Z_\xi\). The four genuine moments \(j=1,\ldots,4\) give \(\deg Z_x\le n-5=11-\delta\), **without** requiring the unearned square moment for \(j=0\). At the off-pole labels \(S_* Z_x=x P_*^2 Q\), with both polynomials of degree at most \(15-2\delta\), again strictly below the number of off-pole labels. The identity is thus global. Since \(S(0)\ne0\) was earned, \(S_*(0)\ne0\); coprimality with both \(x\) and \(P_*\) forces \(S_*\) constant if \(Q\ne0\). Now the degree \(15-2\delta\) compared to \(11-\delta\) again requires \(\delta\ge4\).

In either case a nonzero \(Q\) therefore requires \(\delta=4\), as \(\deg S\le4\). There are at most three bad poles, so a good pole exists and is simple in the normalized denominator because \(S_*\) is constant. Its two actual head offsets \(\alpha_1,\alpha_2\) from \(P_*/S_*\) are both nonzero. There is no local exterior \(U_r\) component at this pole, and the true \(\eta\)-pool is \(\theta_\xi S_*(\xi)\ne0\). Its shifted linear moment is zero, and its shifted square moment is \(-\alpha_1\alpha_2\theta_\xi S_*(\xi)\), by the quadratic equation of the two offsets. The global square identity demands this shifted square be zero after multiplication by \(Q\), impossible. In the second interpolation with \(Z_x\) the same conclusion follows by cancelling the nonzero Gauss root \(\xi\) at this actual pole. Thus \(Q=0\) for every \(\mathbf d\in M_3\), proving \(M_3\subset U_r\).

This contradicts the already verified third-space exclusion. No assumption was made about a terminal pole, individual mask output signs, or equal raw weights.

## Replay

The two paths check the exact 42 ordered Gauss cardinal primitives using distinct expansion/evaluation forms and the degree inequalities for every possible \((\delta,s_p)\), including the different \(Z_x\) interpolation. The mask-algebra and chronological proof, and the true square/weight pairings, are supplied by the written argument. This is a scoped real exclusion, not a whole-tableau Lean result or an unrestricted stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
