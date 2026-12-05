# Intrinsic principal-defect norms, exact cancellation, and structural visibility

**Recommendation.** Retain the maximum relative principal tree defect (with its separate chain specialization) as a simple default. A random-recursive-tree RMS has a clean combinatorial and numerical interpretation, and improves the named order-six sample. It does not improve robustly across orders five to eight or deliberately fixed-stability-polynomial controls. Different norms answer different exact calibration questions; none captures the signed directions of all principal errors.

## 1. A common framework for the norms

Let \(n=p+1\), let \(t\) range over trees of order \(n\), and let \(\sigma(t)\) denote the order of its automorphism group. Define

\[
r_t\coloneqq t!\,\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)-1,
\qquad
e_t\coloneqq \frac{r_t}{t!\sigma(t)}.
\tag{1}
\]

The principal local error is \(h^n\sum_t e_t F_t\). The usual principal coefficient 2-norm is \(\|\mathbf e\|_2\); the maximum relative defect is \(\|\mathbf r\|_\infty\).

The number of increasing labelings of shape \(t\), on vertex labels \(1,\ldots,n\) with parents smaller than children, is \(n!/(t!\sigma(t))\). Distribute the nonroot labels among the child subtrees, divide by multiplicities of identical child shapes, and apply the same count within each subtree. This proves the count by induction. The total number of such labeled trees is \((n-1)!\): every label \(j>1\) chooses a parent from the \(j-1\) earlier labels. Hence

\[
\pi_t\coloneqq\frac{n}{t!\sigma(t)},\qquad
D_{\rm rec}\coloneqq\left(\sum_t\pi_t r_t^2\right)^{1/2}
\tag{2}
\]

are respectively the probability of a shape in a uniform increasing labeled rooted tree (random recursive tree) and its relative-defect RMS. This is a canonical combinatorial experiment with no fitted constants, not a probability distribution of real ODE workloads.

It unifies the other norms: \(\sum_t\pi_t|r_t|=n\|\mathbf e\|_1\), and \(n^2\|\mathbf e\|_2^2=\sum_t\pi_t^2r_t^2\). Dividing the latter by \(\sum_t\pi_t^2\) gives the conditional mean-square relative defect when two independent recursive trees have the same shape. The maximum relative defect is the worst shape instead of the mean or RMS. Since the minimum probability is \(1/(n-1)!\), attained by the chain,

\[
\|\mathbf r\|_\infty/\sqrt{(n-1)!}\le D_{\rm rec}\le\|\mathbf r\|_\infty.
\]

Both bounds are sharp among unrestricted-stage tableaux: prescribe a sole nonzero minimum-probability defect or equal absolute defects in all shapes. The earlier finite-stage evaluation-basis construction realizes these profiles.

For a signed control, consider \(f(y)=e^y\). All elementary differentials of grade \(n\) equal \(e^{ny}\), and the exact flow from zero is \(-\log(1-h)\). Its relative principal error is therefore \(|\sum_t\pi_t r_t|\). Its principal global error at any fixed \(T<1\) has the same signed ranking, since every tree has the same differential along the flow and is propagated by the same scalar variational flow. This is exact on that particular equation, not a generally informative unsigned norm.

## 2. Sharp calibration on actual polynomial ODEs

We can realize **any** local or global principal-error Gram matrix, not just formal combinations of elementary differentials.

Fix a real matrix \(L\) with one column per grade-\(n\) tree. For each tree, allocate separate coordinates for every vertex of its proper child subtrees. Each coordinate derivative is the product of its child coordinates (empty product one). Introduce one output coordinate for each row of \(L\), whose derivative is the sum of the root-child products, with coefficient \(t!L_{it}\) for tree \(t\). No output feeds any other derivative.

By induction on a proper subtree \(u\), its solution over one step is a polynomial of degree at most \(|u|\), with leading coefficient \(1/u!\), independent of its starting state. Likewise its vector of stage derivatives has highest-degree term \(h^{|u|-1}\boldsymbol\Phi_u(A)\); its numerical step polynomial has degree at most \(|u|\). Since \(|u|\le p\), order \(p\) makes the proper coordinates exact for every \(h\) and initial state. Each output has degree at most \(n\); its lower step coefficients agree by order \(p\), and its highest coefficient difference is the corresponding row of \(L\mathbf r\). This yields one-step output error exactly \(h^nL\mathbf r\), regardless of state. The output errors then add without feedback. At \(T=Nh\),

\[
\mathbf y_h(T)-\mathbf y(T)
=\begin{pmatrix}\mathbf0\\Th^pL\mathbf r\end{pmatrix}
\tag{3}
\]

exactly, without higher-order terms. At grade \(n\) the calibration elementary differentials occupy only output coordinates; the output-coordinate matrix is constant along the solution. Thus arbitrary PSD Gram matrices are attained by factoring them as \(L^{\mathsf T}L\).

If \(F_t\) are the grade-\(n\) elementary-differential columns, then \(L_t=F_t/(t!\sigma(t))\). The following envelopes for principal error, or for global error in (3) divided by \(Th^p\), are sharp:
- With \(\|F\|_F\le1\), the envelope is \(\|\mathbf e\|_2\), by Cauchy–Schwarz. Attain it with columns parallel to a unit output vector and signed coefficients proportional to \(e_t\).
- With \(\sum_t\|L_t\|_2\le1\), the envelope is \(\|\mathbf r\|_\infty\). Take solely a largest-defect column.
- With \(\|L\|_F\le1\), the envelope is \(\|\mathbf r\|_2\). This is the minimax norm over every trace-normalized relative Gram shape, not the maximum relative defect.
- With \(L=\operatorname{diag}(\sqrt{\pi_t})\), (3) gives exactly the recursive RMS (2) after division by \(Th^p\).

These are different mathematically meaningful normalizations, not evidence for one particular weighting of actual application trajectories.

**Falsification of every unsigned principal norm.** Using the earlier Boolean-evaluation basis, construct two order-four tableaux with the same 85-stage block-diagonal matrix \(A\) and Taylor-\(P_5\) stability polynomial. Their grade-five relative defects are respectively \((1,1)\) and \((1,-1)\) on two branched trees, zero elsewhere. All lower conditions hold; the grade-five chain is exact and higher chains vanish because the matrix has five-stage blocks. Thus *every* absolute principal residual agrees. The one-output calibration with row \((1,1)\) is exact for the second method but not the first; row \((1,-1)\) reverses the ranking. The exact replay verifies these two output cancellations plus a third arbitrary linear direction at one to three steps, from both zero and nonzero initial states. No ensemble of unsigned residual norms distinguishes the pair. The same construction also fixes an arbitrary prescribed finite stability polynomial by enlarging the Boolean evaluation block through its degree.

The replay independently enumerates increasing parent maps through order seven and checks the normalization in (2) through order nine. These are mathematical calibration examples, not additional application counts.

## 3. Exact dimension limit of a fixed-polynomial six-stage family

The benchmark's six-stage matched family uses internal nodes \(u,v\) and scalar stability coefficient \(\alpha=v(2-5u)/240\). The symbolic replay calculates all 17 lower conditions and all grade-six elementary weights over \(\mathbb Q(u,v)\) exactly, whenever the defining denominators are nonzero.

For fixed nonzero \(\alpha\), put

\[
(g_1,g_2,g_3,g_4)\coloneqq
\left(\frac{1-u-v}{20},\frac{1-3v}{20},
\frac{1-240\alpha-2u}{5},\frac{1-720\alpha}{5}\right).
\tag{4}
\]

Every one of the twenty grade-six relative residuals equals a \(g_j\) or \(-5g_j\). Exact multiplicities:

| multiplier | \(g_1\) | \(g_2\) | \(g_3\) | \(g_4\) |
|---|---:|---:|---:|---:|
| 1 | 5 | 2 | 3 | 1 |
| -5 | 4 | 1 | 3 | 1 |

The fourth entry is fixed; the chain is \(-5g_4\). Therefore \(\|\mathbf r\|_\infty=5\max_j|g_j|\), while \(D_{\rm rec}^2=33g_1^2/10+g_2^2+5g_3^2/4+g_4^2/4\). The signed-exponential control equals \(|g_1|/5\); it misses other dimensions.

The whole vector is affine in \((u,v)\), with exact signed span dimension three and affine dimension two. Every quadratic principal loss (local or propagated) is consequently quadratic in \(u,v\). The fixed-polynomial identity \(5uv=2v-240\alpha\) removes its mixed term. All squared principal losses belong to

\[
\operatorname{span}\{1,u,v,u^2,v^2\}.
\tag{5}
\]

On an open admissible parameter interval with \(\alpha\ne0\), these functions are independent: \(v=240\alpha/(2-5u)\) has a simple pole, eliminating first the double-pole coefficient \(v^2\), then \(v\), then the polynomial terms in any putative relation. The coefficient map from \((1,u,v)\) to the full residual has rank three (checked symbolically also at \(\alpha=1/720\)). Since the possible calibrated Gram forms span the symmetric forms on this subspace, (5) is the exact entire linear space of losses. At most **four** independent comparison directions remain after removing constants. This explains why norm rankings can agree almost perfectly on one family even when they differ on more general tableaux.

## 4. Time/state derivative support: an exact visibility criterion

For \(y'=f(t,y)\), augment with the clock \(t'=1\). Fix a downward-closed set \(S\subseteq\mathbb N^2\) of allowed derivative bi-degrees: a partial derivative \(\partial_t^aD_y^b f\) outside \(S\) vanishes identically. At a tree vertex with \(k\) leaf and \(\ell\) nonleaf children, a necessary and sufficient visibility criterion (for individual necessity of that elementary weight on the whole class) is

\[
\exists a\in\{0,\ldots,k\}:\quad(a,k+\ell-a)\in S,
\tag{6}
\]

at every vertex. Nonleaf augmented elementary differentials have time component zero; only leaf directions supply time arguments. Expanding the leaf arguments in time and state proves sufficiency for vanishing of forbidden trees. Conversely, for each allowed vertex select \(a\) of its leaves to represent the clock. Keep separate constant-derivative coordinates for all remaining leaves and internal vertices, and let each vertex derivative be \(t^a\) times the product of its state-child coordinates. Its derivative support is allowed by downward closure. From zero time and state, the stage clock is \(h\mathbf c=hA\mathbf1\); both clock leaves and state leaves therefore produce the same factors in the Butcher recursion. The exact root value is \(h^{|t|}/t!\), and the RK root value is \(h^{|t|}\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)\). Hence each visible tree is individually necessary. This assumes the usual \(c=A\mathbf1\) clock convention. Arbitrary shared output combinations and the finite-step calibration (3) extend to visible trees also: each output's highest step coefficient remains independent of state and time of step start.

Specializations:
- Autonomous degree at most \(d\): every vertex has at most \(d\) children. Autonomous affine sees only the chain.
- Degree at most \(d\) in state, smooth in time: every vertex has at most \(d\) **nonleaf** children.
- Joint polynomial time degree \(\le e\), state degree \(\le d\): at every vertex \(\ell\le d\) and \(k+\ell\le d+e\).
- Constant matrix with arbitrary time forcing: the only visible trees are unary chains terminating in a bush, including the pure chain. There are \(n-1\) at grade \(n\ge2\).
- Time-variable affine matrix: nonleaf vertices form one spine, with any number of leaf children. These correspond to compositions of \(n\) with final part \(\ge2\), giving \(2^{n-2}\) shapes.
- Time-polynomial affine with time degree one: similarly restrict spine parts, giving Fibonacci numbers \(F_n\) (\(F_1=F_2=1\)).
- Pure quadrature \(f(t)\): just the bush.

For example, the following exact counts show why “linear in the state” is not the same as the scalar stability-polynomial test.

| tree order | autonomous affine | constant matrix forced | variable affine | time-degree-one affine | degree-two state | all |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 5 | 16 | 8 | 20 | 20 |
| 7 | 1 | 6 | 32 | 13 | 47 | 48 |
| 8 | 1 | 7 | 64 | 21 | 111 | 115 |
| 9 | 1 | 8 | 128 | 34 | 270 | 286 |

The replay checks the counts through grade ten and 297 exact rational clock-stage calibrations spanning five supports. Symbolic polynomial-degree classification of existing atlas equations gives conservative rectangles in \((a,b)\) when general smooth expressions prevent an exact coefficient-level simplification. In 248 actual atlas state/order records having forbidden trees, their independently computed mixed-jet Gram diagonals were identically zero. Variable affine Mathieu and driven optical Bloch have 16/32/64/128 potentially visible shapes at grades six through nine. The atlas has four explicitly time-dependent equations; the Earth expansion adds one to the control sample, so the time-dependent subset is still small.

A structured problem profile can omit the invisible trees from the relative maximum, or condition the recursive distribution on the visible subset. These are conditional scores, not new universal tableau columns. Tested on the existing raw losses, the restricted maximum changed little: p5 .928→.928, p6 .848→.849, p8 .749→.751, both fixed-polynomial mixture scores unchanged. Conditional recursive RMS improved modestly (mixtures .552→.558 and .532→.552; named p8 .572→.596), but did not win uniformly. Thus the theorem is valuable for mathematical taxonomy and future specifically time-dependent tests, not yet grounds for proliferating scores.

## 5. Existing finite-step comparisons and holdout robustness

Reused the high-order named rational tableaux and application atlas's measured exact-arithmetic local increment errors. The independent fixed-polynomial controls are eight parameter values for each of two six-stage stability coefficients and ten/nine positive mixtures at coefficients \(1/720,1/800\), respectively. For mixtures, comparisons require disjoint ancestor construction families. No new numerical solves were run by this packet.

Named comparisons cover 48 atlas equations after alias exclusions, two states and two meshes, twelve broad domains. The six-stage controls have 47 informative equations. The mixture controls have 60 nonlinear informative equations from the Earth and other application atlases, seventeen broad domains and only twelve distinct between-ancestry comparison groups. Truth ties are omitted; predictor ties count half. Pair-order correctness is averaged hierarchically by source, domain, subtype, duplicate group, case, regime and allowed pair. Repeated states and mixture siblings are not independent samples.

| suite | relative maximum | principal coefficient 2-norm | recursive RMS | relative 2-norm |
|---|---:|---:|---:|---:|
| named p5 | .928 | .878 | .905 | .911 |
| named p6 | .848 | .774 | .890 | .838 |
| named p7 | .871 | .834 | .834 | .834 |
| named p8 | .749 | .333 | .572 | .749 |
| six-stage \(1/720\) | .850 | .850 | .850 | .851 |
| six-stage \(1/1000\) | .788 | .796 | .796 | .793 |
| mixtures \(1/720\) | .638 | .546 | .552 | .623 |
| mixtures \(1/800\) | .551 | .570 | .532 | .467 |

Norm comparisons use exact rational squared norms (the squares have the same rankings). The recursive RMS's gain on named p6 survives deleting any single domain (+.037 to .049) or tableau family (+.015 to .063), but its loss on named p5 and p8 also survives every domain deletion. On the \(1/720\) mixtures it loses against the relative maximum with every domain deletion (−.102 to −.070) or ancestor deletion (−.112 to −.045). On \(1/800\) mixtures it also loses under every domain deletion (−.048 to −.001). These sensitivity ranges are not population confidence intervals. There is no good empirical reason to add this extra score as a universal default.

## 6. Global cancellation and identifiable directions

Even knowing the true problem-side diagonal weights of the Gram form \(Q\), the unsigned predictor \(\sum_t Q_{tt}r_t^2\) misses off-diagonal terms. The sum-of-absolute-contributions ratio

\[
\sqrt{\mathbf r^{\mathsf T}Q\mathbf r}\big/
\sum_t |r_t|\sqrt{Q_{tt}}\le1
\]

quantifies directional cancellation by the triangle inequality. It is a problem-side diagnostic. For the two positive mixture blocks the local principal medians are .273/.345; global propagated medians are .511/.577 (the smallest ratios below .01). Even the true problem-diagonal RMS ranks only .639/.609 on local principal losses and .682/.497 on global principal losses. The global comparison uses the prior twelve retained polynomial case variants at two horizons, the local comparison uses the independently contracted atlas derivatives. Selecting a different unsigned weighting alone cannot capture all these cancellations.

A tableau sample tests a problem Gram only through its restriction to the span of its signed residual vectors. For pair rankings the specifically observable directions lie in

\[
\operatorname{span}\{\mathbf r_i\mathbf r_i^{\mathsf T}
-\mathbf r_j\mathbf r_j^{\mathsf T}:i,j\}.
\tag{7}
\]

Its exact rank bounds the comparison directions accessible to this sample. Compute it via the small Gram matrix of these differences, using \(\langle aa^{\mathsf T},bb^{\mathsf T}\rangle=(a^{\mathsf T}b)^2\); no dimension threshold is fitted.

| suite | signed span rank | affine rank | comparison rank | local effective shape count on span |
|---|---:|---:|---:|---:|
| six-stage \(1/720\) | 3 | 2 | 4 | 2.878 |
| six-stage \(1/1000\) | 3 | 2 | 4 | 2.939 |
| mixture \(1/720\) | 6 | 5 | 9 | 4.255 |
| mixture \(1/800\) | 6 | 5 | 8 | 4.557 |
| named p5 | 10 | 10 | 11 | 5.809 |

The local effective shape count uses the previous continuous hull diagnostic restricted to the span. Contrast the approximately nine effective local shapes in the full atlas relative residual space. Its numerical value depends on the chosen residual metric: mixture \(1/720\) becomes 4.752 in the usual symmetry-coefficient Euclidean coordinates rather than 4.255 in relative coordinates. Exact cone redundancy and rank are invariant under consistent invertible coordinate changes, but numerical conditioning and shape capacities are not. A low empirical error-factor count may reflect the **method sample's directional limitations**, not the entire geometry of RK error or real applications. The arbitrary calibration and fixed-polynomial counterexamples preclude interpreting a handful of empirical factors as a universal sufficient invariant.

## Reproduction

This packet depends on the previous linear-remainder-and-branch-geometry, geometry-coverage, and global-principal-error sibling packets (development names finite-step, coverage, global-geometry). Generate their local/global Gram files if absent. The additional p6/p7 mixed-jet script uses only the existing atlas equations and independently supplied states; its maximum normalized Taylor-coefficient cross-check discrepancy is \(8.24\times10^{-15}\). The three comparison arguments specify the high-order trajectory benchmark, separate application atlas, and factor worker's pedigree mixture experiment, including Earth catalog, fractions and loss receipts. Original solver caches can be regenerated with those packages' scripts if absent.

    python calibration.py
    python symbolic_six.py
    python midorder_grams.py ATLAS_DIRECTORY
    python norms_compare.py HIGHER_ORDER_DIRECTORY ATLAS_DIRECTORY PEDIGREE_DIRECTORY
    python holdout_norms.py HIGHER_ORDER_DIRECTORY ATLAS_DIRECTORY PEDIGREE_DIRECTORY
    python time_visibility.py HIGHER_ORDER_DIRECTORY ATLAS_DIRECTORY PEDIGREE_DIRECTORY

Only sources and compact receipts need be copied. The generated Gram matrices/JSON are reproducible and need not be stored again. Exact algebraic/symbolic and empirical claims are distinguished; no Lean theorem or stage-count advance is claimed.
