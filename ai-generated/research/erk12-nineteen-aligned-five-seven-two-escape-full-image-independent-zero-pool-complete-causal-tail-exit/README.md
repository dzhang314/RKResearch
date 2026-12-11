# The sole middle pair clock and tail-kernel equation: complete independent-marker zero-pool exit

**Scope.** Retain the full ordinary-image, single-clock, two-escape real width-nineteen ERK12 chart of aligned \((f_5,f_6)=(5,7)\), with independent fifth endpoint-marker \(m=D_5(c)+e_1-e_{19}\). In its nonuniform square \(v^2=vR_3+mQ_1\), \(Q_1\ne0\), suppose that all numerical \(Bv\)-pools vanish, so the exact seven active double labels and one nonfixed silent label of the [Cauchy census](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md) apply.

**This entire scoped nonuniform zero-pool chart is now excluded.** The final proof below closes every distinct-physical-half both-fresh chronology with exactly two cross singleton matches, including all remaining asymmetric subcases. Together with the earlier causal and shared-half/repeated-inlet exclusions, this exhausts the hypothesized chart.

The chief new ingredient is more general than this zero-pool closure: in any independent-marker both-fresh chart with exactly one complete equal-clock pair inside the five middle positions, its physical clock is an explicit rational function of the two inlet half scales alone. A second small polynomial constraint follows from the rank-three causal tail kernel. These statements do not require the zero-pool Cauchy formula; for example they restrict the nonzero-pool \(L=12\) branch. We do **not** assert an unrestricted ERK12 lower-bound increase: the real stage interval remains **19--20**. Written exact proof and characteristic-zero/good-place replay, not native Lean.

## 1. Exactly one complete middle pair is necessarily at an end

Assume both inlets are fresh. Let their actual paired first-inlet clocks in physical coordinates be \(p=2t,\ q=1-2u\) and their scalar grade-four zero-inlet seeds
\[
f(X)=X^2(X-p)^2,\qquad g(X)=(1-X)^2(X-q)^2.
\]
Their actual middle representatives are \(u_f,u_r\). By the [sparse-endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md), both actual grade-five middle restrictions have rank four, their pure hidden extremal reads are nonzero, the actual strict middle matrix has \(\operatorname{rank}A_M=\operatorname{rank}G_A\ge3\), and the grade-four seed commutator identities are exact in the middle. All these statements apply regardless of the scalar pools.

Suppose there is exactly one complete equal-clock pair in the five middle sites. The earlier two-pair causality theorem excludes rank four of \(G_A\) in this case, so \(A_M\) has rank three. The paid three-step pairing is
\[
u_r^{\mathsf T}B_M A_M^3 u_f=\int_0^1 g\,J^3 f>0
\]
using nonnegative nonzero real seed polynomials and \(J\) integration from zero. If \(j\) is the earliest nonzero middle read of \(u_f\), and \(k\) the latest nonzero middle read of \(u_r\), then a length-three strictly causal path implies \(k-j\ge3\). If \((j,k)=(1,4)\) or \((2,5)\), any such path must be the consecutive four-index path. Its first and last subdiagonal taps are nonzero. The exact seed commutator at each end would then force two disjoint equal-clock pairs, contradiction. Hence \(j=1,k=5\).

If both \(c_1\ne c_2\) and \(c_4\ne c_5\), reading those commutators gives \(a_{21}=a_{54}=0\). All length-three paths are then blocked, contradiction. Thus the sole complete pair is either physical middle positions \(1,2\) or \(4,5\). Reflect if necessary to assume it is the first two; this preserves the genuine two inlets with half scales exchanged and all hypotheses. Write its common clock as \(\lambda=c_1=c_2\). The last two middle clocks differ, so the reflected seed commutator gives \(a_{54}=0\).

A nonzero strictly causal length-three path in this matrix must now be \(1\to2\to3\to4\) or \(1\to2\to3\to5\), since all other four-index paths require \(a_{54}\). Thus \(a_{21}\ne0,\ a_{32}\ne0\), and at least one of \(a_{43},a_{53}\) is nonzero. The first three columns are independent, while the last two columns vanish by strictness and \(a_{54}=0\). Consequently
\[
\ker A_M=\operatorname{span}\{e_4,e_5\}.
\]
Moreover the last three columns of \(A_M^2\) vanish: \(A_M e_3\) is supported on the last two sites, which are killed by \(A_M\). Thus \(A_M^2\) uses only its first two source columns, both at the same clock \(\lambda\), and the following is an **exact actual matrix identity**:
\[
A_M^2 C_M=\lambda A_M^2.                               \tag{1}
\]

## 2. The pair clock depends only on the half scales

Pay (1) against the seed columns at both ends. The total grade on the marked side is \(4+2+1+4=11\), i.e. order twelve. The scalar models give
\[
\boxed{\displaystyle
\lambda=\frac{\int_0^1 g(X) J^2[X f](X)\,dX}
               {\int_0^1 g(X)J^2 f(X)\,dX}.}           \tag{2}
\]
The denominator is strictly positive because \(f,g\) are nonnegative nonzero. The numerator is also positive and strictly smaller than the denominator: \(J^2 h(X)=\int_0^X(X-Y)h(Y)\,dY\) and \(0<Y<1\) on the nonzero integration region. Hence \(0<\lambda<1\).

Let \(n(t,u),l(t,u)\) be the jointly scaled integer numerator and denominator obtained by the exact integral calculation:
\[
\begin{aligned}
n={}&3960t^2u^2-1320t^2u+132t^2-1760tu^2+528tu-48t\\
 &+220u^2-60u+5,\\
l={}&10560t^2u^2-3960t^2u+440t^2-3960tu^2+1320tu-132t\\
 &+440u^2-132u+12 .
\end{aligned}
\]
They have a common positive rational scaling from the original integrals, so \(l,n>0\) at the actual half scales. Equation (2) says \(\lambda=n/l\). Local two-peer rank prevents this complete new middle pair from sharing any earlier nondirty inlet label; in particular \(\lambda\ne p\). All these facts hold in any independent-marker both-fresh chart with exactly one complete middle pair, not just zero \(Bv\)-pools.

## 3. The scalar null model of the tail kernel

Use the invertible full anchored once-advanced pairing matrix \(B_J\) of the previous sparse-endpoint theorem, with polynomial bases \(X^j\) and \((1-X)^i\), \(1\le i,j\le5\). Write the two fresh derivative model forms as \(\ell_f,\ell_r\). The rank-three restriction \(G_A\) has a nonzero right null model \(\pi\) whose coefficient column can be taken to be
\[
(\pi_1,\ldots,\pi_5)^{\mathsf T}=B_J^{-1}\ell_r^{\mathsf T},
\qquad \ell_{r,i}=i(2u)^{i-1}-\bar\rho\,\delta_{i1}.
\]
Here \(\bar\rho\ne0\) is the actual reflected fresh derivative parameter. The vector \(\pi\) belongs to the forward model hyperplane, hence \(\pi(0)=0\) and
\[
\pi'(p)=\rho\,\pi'(0)                                   \tag{3}
\]
for the actual nonzero forward fresh derivative parameter \(\rho\).

The genuine grade-five prefix-zero representative of \(\pi\) is killed by \(A_M\): its advance has zero pairing with all reflected middle columns, and has zero first middle coordinate by strictness, while their annihilator line has nonzero first coordinate. Thus its middle restriction is supported on the last two sites by the actual kernel description in §1. In particular it vanishes at both physical peers of the first middle pair.

Normalize the forward harmonic \(v\)-reads as \(F(X)=X^2(p-X)\). Let \(t,a,b\) be the three forward early harmonic labels (the half clock and two fresh new labels). They are distinct nonzero labels avoiding \(p\), and the completed first pair \(p\) has two genuine unequal \(v\)-reads. Away from the literal endpoints and quadratic pair, the actual representative of \(\pi\) has form
\(\Pi(c)+vR_2(c)\), where \(\Pi=\pi+\gamma D,\ D=D_5\), and \(R_2\) has degree at most two. The two zero reads at \(p\) force \(R_2(p)=0\) and \(\gamma=-\pi(p)/D(p)\), with \(D(p)\ne0\). Write \(R_2=(X-p)L_1\) for affine \(L_1\). At its three early harmonic labels the pure product is \(F R_2=-f L_1\), and the scalar-plus-marker part cancels it. Thus
\[
\Pi=f L_1+H_4 L',\qquad H_4=(X-t)(X-p)(X-a)(X-b)
\]
for another affine \(L'\). The degree bound is five and these four distinct roots ensure the division identity.

At the two new middle \(\lambda\)-peers the representative vanishes; their unequal \(v\)-reads force \(R_2(\lambda)=\Pi(\lambda)=0\). Since this new complete pair label is distinct from every earlier label, \(L_1(\lambda)=0\) and then \(L'(\lambda)=0\).

Importantly, \(L'\) is not the zero polynomial. Otherwise evaluating \(\Pi=f L_1\) at zero would give \(\gamma=0\), then \(\pi=f L_1\). For any nonzero affine \(L_1\), the derivative of \(J[f L_1]\) has at most one sign change on \((0,1)\), since \(f\ge0\). Its integral starting at zero also has at most one sign change. Consequently a suitable affine multiplier \(k\) (constant for fixed sign, or \(X\) minus the unique sign-change point with an appropriate sign) makes \(k J[f L_1]\) have constant nonzero sign except at its isolated zeros. Integration against the nonnegative nonzero reflected seed \(g\) is then nonzero. But \(g\) and \(Xg\) both belong to the reflected grade-five model space (the seed and its clock mark), so both those integrals must vanish for the null model \(\pi\). This contradiction proves \(L'\ne0\).

Set \(\Sigma=1/t+1/p+1/a+1/b\), legitimate since all four labels are nonzero. From \(f(0)=f'(0)=0\), \(D(0)=-1,D'(0)=20\), the constant and linear coefficients of \(L'\) are
\[
[L']_0=-\gamma/H_4(0),\qquad
[L']_1=(\pi'(0)+\gamma(20-\Sigma))/H_4(0).
\]
The true fresh-marker calibration gives \(tD'(p)=\rho(20t-2-h)\), with \(h=t/a+t/b\). Therefore \(\Sigma=20-1/p-D'(p)/\rho\). The exact root \(L'(\lambda)=0\) gives
\[
\lambda\bigl(\pi'(0)+\gamma(1/p+D'(p)/\rho)\bigr)=\gamma .
\]
In particular \(\gamma\ne0\), because \(\lambda>0\) and \(\gamma=0\) would give both coefficients of \(L'\) zero.

Using (3), multiply the last equation by \(\rho\pi'(0)\) and substitute \(\gamma=-\pi(p)/D(p)\). This yields, without dividing by \(\pi'(0)\), two necessary equations
\[
\begin{aligned}
D(p)\pi(\lambda)-\pi(p)D(\lambda)&=0,\\
\bigl((\lambda-p)\pi(p)-\lambda pD(p)\pi'(0)\bigr)\pi'(p)
+\lambda p\pi(p)D'(p)\pi'(0)&=0 .                         \tag{4}
\end{aligned}
\]
The first is just the already earned \(\Pi(\lambda)=0\); the second follows from the true root of the affine quotient. These are polynomial conditions in the reflected derivative parameter \(\bar\rho\) of degree one and two respectively, with all other quantities depending only on the two half scales.

Substitute the known \(\lambda=n/l\), clear \(l^5\) in the first equation and \(l\) in the second, and exactly divide the first by \(n-p l\ne0\). Denote the resulting integer polynomials by \(C_1(t,u,\bar\rho),C_2(t,u,\bar\rho)\). They have multidegrees \((12,12,1),(12,10,2)\).

The exact integer resultant in \(\bar\rho\) has bidegree \((36,26)\) and is exactly divisible by
\[
t\,u^2D(2t)\,n^2(2t\,l-n).
\]
All these factors are earned nonzero guards: \(t,u\ne0,D(p)\ne0,n>0,\lambda\ne p\). The primitive residual quotient \(T_0(t,u)\) has bidegree \((23,18)\). Thus
\[
\boxed{T_0(t,u)=0}                                      \tag{5}
\]
is another necessary constraint on the two half scales **in any** independent-marker both-fresh chart with exactly one complete middle pair. There has been no division by an unknown derivative coefficient or by an eliminated polynomial leader.

## 4. Distinct physical halves, zero pools, exactly two overlaps: finite exit

Now specialize to the zero-pool chronology with two fresh inlets and exactly two cross singleton matches, and suppose the physical first-half clocks \(t,r=1-u\) are distinct. Its number of wholly middle complete pairs is \(n_{\rm pairs}=2-6/2+2=1\), so the preceding analysis applies. We deliberately use \(n_{\rm pairs}\) here to distinguish this count from the polynomial numerator \(n(t,u)\).

There are four pairwise distinct nonfixed known early labels \(t,p,r,q\), with \(p=2t,q=1-2u\). By the exact Cauchy reconstruction, the complementary monic quartic \(N\) of the eight-label hull is determined by the jointly scaled integer coefficients \(N_i(t,u)\), \(0\le i\le4\), with \(N_4\ne0\). The new complete middle pair clock \(\lambda\) is one of the four roots of \(N\). Therefore
\[
L(t,u)=\operatorname{pp}\sum_{i=0}^4N_i(t,u)n^i l^{4-i}=0
\]
is an integer gate of bidegree \((16,16)\). The actual denominator \(l\) is positive.

The exact integer resultant of \(L,T_0\) in \(u\) has degree 656. It is exactly divisible by \(D(2t)^8 h_8(t)^{24}\), with the residual primitive polynomial \(P_{424}\) of degree 424, where
\[
\begin{split}
h_8={}&5749920t^8-9060480t^7+6174520t^6-2370808t^5\\
&+560956t^4-84040t^3+7841t^2-420t+10.
\end{split}
\]
The first factor is an earned nonzero guard. In the degree-eight quotient algebra \(\mathbb Q[t]/h_8\), use exact unit inverses in the univariate \(u\)-Euclidean algorithms for \(L,T_0\). Their common gcd has degree four, and its squarefree radical is linear and **divides the actual positive denominator \(l(t,u)\)**. Thus this entire degree-eight stratum is excluded too, including repeated roots and any apparent rational-clock pole.

The remaining factor \(P_{424}\) is irreducible over \(\mathbb Q\). The exact replay verifies full-degree squarefree factorizations at primes \(13,17,19,23\), each factor by its Rabin test, and the intersection of possible characteristic-zero factor degrees; only \(0,424\) remain.

Use the good place at prime 43 with simple residue \(t=16\) of this irreducible field. The two polynomials \(L,T_0\) retain their full \(u\)-degrees 16 and 18 at that residue and have common gcd \(u-2\). Any actual \(u\) is therefore algebraic and integral at a place extending this one, with forced residue \(u=2\). At these residues both \(N_4\) and \(l\) are units, the monic quartic is squarefree and equals \([14,7,39,18,1]\) in ascending coefficient order, and the actual new pair clock \(\lambda=n/l\) reduces to 9. The three residual roots form the monic cubic
\[
C=N/(X-\lambda)=[8,24,27,1],
\]
whose distinct residue roots are \(2,22,35\). All actual roots of \(N\) are integral at a further splitting place; since its residue is squarefree, their reductions remain distinct. In particular no other actual label of the quartet can reduce to \(\lambda\).

In every distinct-half two-overlap chronology, any new forward harmonic label is either the opposite half \(r\) or one of the other three residual roots: the first-pair hosts \(p,q\) cannot recur, the forward half \(t\) is not a new harmonic label, and the complete new middle pair \(\lambda\) uses both of its physical peers in the middle. A true forward fresh pair must therefore be either \(\{r,x\}\) for one residual root \(x\), or two distinct residual roots. We even allow the silent label among these residue candidates, an enlargement of the actual choices. Test the actual fresh-marker polynomial
\[
K_t(a+b,ab)=tD'(2t)(ab)^2-(4t^2-2t(a+b)+ab)
((20t-2)ab-t(a+b))
\]
on this finite residue set. For \(r=1-u\) and residual roots ordered \(2,22,35\), the three cross tests are \(21,10,37\); the three unordered residual-root pairs have tests \(2,20,25\), all nonzero modulo 43. Hence no possible forward fresh pair satisfies its genuine equation in that residue field. This is a contradiction for every characteristic-zero algebraic lift of the irreducible degree-424 factor. In particular it closes all distinct-half two-overlap patterns at once, without assuming unequal half scales or choosing which half clock crosses.

All characteristic-zero resultants and guard divisions here are computed directly over the integers. The finite residue check is only used on a completely specified irreducible field and a full-degree, integral, squarefree reduction; unknown clocks are never assumed to reduce without earning these integrality conditions.

## 5. Exhaustion and implications for other pool branches

The exact inlet theorem says each end is either fresh or repeat. In the nonuniform zero-pool census:

* Both-repeat chronologies are excluded by the earlier [shared-half](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-shared-half-exit/README.md) and [distinct-half](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md) proofs.
* One-fresh chronologies with a shared singleton or equal scales are excluded by the earlier [fresh-pair](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-fresh-pair-norm-and-exits/README.md) and [noninitial-cross](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-one-fresh-noninitial-cross-exit/README.md) results. Their last unequal no-cross possibility is excluded by the [causal three-step exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-one-fresh-no-cross-causal-exit/README.md).
* Both fresh requires one, two or three cross singleton matches by the exact seven-active-label count. One overlap is excluded by the sparse-endpoint causal theorem (positive three-step pairing but no complete middle pair). Three overlaps are excluded by the [all-cross fresh theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-causal-rank3-and-all-cross-fresh-exit/README.md). With two overlaps the physical halves either coincide, excluded by the [shared-half twice-overlap theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-fresh-shared-half-two-overlap-exit/README.md), or are distinct, excluded in §4 above.

This exhausts the nonuniform independent-marker **zero numerical \(Bv\)-pool branch**. All other full-image independent-marker branches remain separate.

There is a useful further structural consequence for the nonzero-pool branch. Write \(L_{\rm labels}\) for its number of distinct nondirty nonendpoint labels, so \(10\le L_{\rm labels}\le13\) and the number of doubles is \(d=15-L_{\rm labels}\). With both fresh, two complete double hosts \(p,q\) are already early. The sparse-endpoint positivity theorem forces at least one complete adjacent double pair wholly in the middle. Thus \(L_{\rm labels}=13\) (only two doubles) is impossible with both fresh. If \(L_{\rm labels}=12\) (three doubles), there is exactly one complete middle pair, so §§1--3 apply: it is an end pair with clock \(\lambda=n/l\), and the two half scales satisfy \(T_0(t,u)=0\). All three double labels are exactly \(p,q,\lambda\); every other nondirty label is singleton. This is an actual additional reduction in the nonzero-pool chart, not a claim that its remaining Cauchy numerators satisfy the zero-pool hull gate \(L\).

## Replay

The exact replay reconstructs the two paid integrals, the integer Cauchy gate, both tail-derivative polynomials, exact nonzero guard quotients and the degree-656 resultant. It checks the degree-eight quotient-algebra denominator exception and the degree-424 irreducibility/good-place proof. Read-only Dot cloud cold runtime 12.334s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
