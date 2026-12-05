# Coordinate-invariant family comparison geometry, RMS versus worst case

**Recommendation.** On a fixed stage/order/stability-polynomial family, retain the signed principal residual profile. A scalar norm is a legitimate summary of an explicitly stated calibration, but not a universal accuracy ordering. One can obtain a mathematically clean RMS or worst-case score **conditional on a specified family and application ensemble**, invariant under changes of residual coordinates. The empirical examples below show that such conditional scores do not universally transfer to held-out domains. They also show that a small number of signed comparison directions can explain nearly all observed variation, without vindicating any single unsigned norm.

This packet reuses the exact eight-tableau ERK4 comparison, the two matched-polynomial ERK5 controls, and the same 48 prior application equations. It does not run any ODE solves, introduce new applications, or claim new stage-count bounds.

## 1. Exact family-specific loss space

For order \(p\), define the vector of signed principal relative residuals by
\[
 (r_t)_{|t|=p+1}\coloneqq
 \left(t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1\right)_{|t|=p+1}.
\]
The principal local error coefficient in a given state metric is \(L\mathbf r\), where the column of \(L\) corresponding to \(t\) is \(F_t/(t!\sigma(t))\), with \(F_t\) its elementary differential in that metric. A problem-side squared principal error is therefore \(\mathbf r^{\mathsf T}G\mathbf r\), \(G=L^{\mathsf T}L\succeq0\). Coherent propagated global loss has the same form with the variationally transported principal error operator.

The earlier ERK4(4) optimization proves that all relative grade-five profiles, including degenerate tableaux, have the nine entries
\[
 (-1,\ 1/4,\ U,\ -U/4,\ V,\ -V/4,\ W,\ -W/4,\ Q),
\]
in the order explained in that proof, with
\(U=(5c_2-2)/2\), \(V=(5c_3-3)/3\), \(W=-(12UV+2U-3V+2)/15\). On the open generic clock region \(Q=N/D\), where
\[
 \begin{split}
 D&\coloneqq4(1-4U)(36UV-4U-24V+11),\\
 N&\coloneqq56U^2V+16U^2-180UV^2+172UV+22U+120V^2+41V+6.
 \end{split}
\]
Thus every signed residual is an injective linear image of
\(\mathbf g=(1,U,V,W,Q)^{\mathsf T}\). Every squared principal loss on this family lies in the span of the 15 products \(g_i g_j\) with \(i\le j\). There is the exact relation
\[
 UV+\frac16+\frac U6-\frac V4+\frac54 W=0.\tag{1}
\]

There are **no other linear relations between these quadratic products**. To verify this, multiply by \(D^2\) and form the rational monomial coefficient matrix of the 15 products. Its rank is exactly 14: the companion script gives an explicit nonzero 14-by-14 minor after dropping \(UV\), together with (1). The generic clock region is open and consists of actual valid tableaux, so a polynomial identity on the family holds identically there. Conversely (1) is unconditional, even on the degenerate families. This proves the stated rank over the entire real ERK4(4) variety.

The earlier exact tree-isolation ODE construction realizes every PSD Gram matrix \(G\) even when the candidate tableaux are restricted in stage count. Because the residual-coordinate map is injective, arbitrary symmetric forms on \(\mathbf g\) lie in the linear span of those physically attainable loss forms. Hence the exact **linear span of all squared principal loss functions has dimension 14, and its quotient modulo constants has dimension 13**. This is a statement about possible comparison functions, not the parameter dimension of the tableau variety.

A set of methods parametrized by two clocks need not have only two independent error-comparison directions. Indeed a quadratic loss on a rational two-dimensional surface is not generically a linear function of the two clocks.

For the earlier matched six-stage fifth-order family at fixed nonzero stability coefficient \(\alpha\), the signed residual spans \((1,u,v)\), and \(5uv=2v-240\alpha\). Its exact comparison-function dimension modulo constants is four, from \(u,v,u^2,v^2\). The eight sampled rational tableaux in each of the two fixed-polynomial panels attain this full rank. For the eight ERK4 tableaux (six algebraic norm optima plus classical and 3/8), the span of signed residual vectors has rank five and the evaluated quadratic products have rank eight; the centered comparison space on this discrete panel therefore has rank seven. This is not merely a floating numerical rank: direct rational interval elimination on the certified algebraic clock enclosures proves nonzero determinants. See panel-rank.txt.

## 2. A coordinate-free normalization, conditional on the method panel

Fix a finite reference panel of distinct candidate signed residual vectors \(\mathbf r_1,\ldots,\mathbf r_k\). Define their second moment
\[
 C\coloneqq\frac1k\sum_{i=1}^k\mathbf r_i\mathbf r_i^{\mathsf T}.
 \tag{2}
\]
For a nonzero-visible problem Gram \(G\), define its normalized loss on a candidate \(\mathbf r\) by
\[
 \ell_G(\mathbf r)\coloneqq
 \frac{\mathbf r^{\mathsf T}G\mathbf r}{\operatorname{tr}(GC)}.
 \tag{3}
\]
The denominator is exactly the mean squared principal loss of the reference methods, not a chosen scale on the individual tree coordinates. It is positive whenever the problem sees any reference method.

This particular normalization is invariant under every invertible change of residual coordinates. If \(\mathbf r'=T\mathbf r\), then \(C'=TCT^{\mathsf T}\), \(G'=T^{-\mathsf T}GT^{-1}\); both numerator and denominator of (3) are unchanged. A problem-wide multiplicative error scale also cancels. Changes of state units with the physical output metric transformed consistently preserve its loss. Ordinary tree-space trace normalization \(\operatorname{tr}G=1\) is not invariant when switching, for example, between relative and conventional principal coefficient coordinates. Equation (3) does not require a choice between those units.

Given an explicit workload probability measure \(\mu\), the normalized RMS objective is
\[
 D_{\rm RMS}(\mathbf r)\coloneqq
 \sqrt{\mathbb E_{G\sim\mu}\ell_G(\mathbf r)} .
 \tag{4}
\]
Given a set \(\mathcal G\) of tasks, the normalized worst-case objective is
\[
 D_{\rm worst}(\mathbf r)\coloneqq
 \sup_{G\in\mathcal G}\sqrt{\ell_G(\mathbf r)} .
 \tag{5}
\]
Both are seminorms (norms if the tasks jointly see every direction on the relevant linear span), and both use signed residual information. The first is the quadratic form of the mean normalized Gram. The second is a supremum of corresponding seminorms and does not require probabilities over workload types. They answer different questions. Equal weight to each reference method, a choice of finite panel, a specified output metric and, for RMS, the workload measure remain explicit assumptions. They are not canonical distributions of all mathematical ODEs or all possible tableaux. Duplicated reference members need not be counted as additional methods.

### The exact worst case over all normalized principal geometries

Let \(S\) denote the span of the reference residuals, of dimension \(d\), and take \(\mathbf r\in S\). The restriction of \(C\) is positive definite on \(S\). After the change of coordinates \(\mathbf x=C^{-1/2}\mathbf r,\ B=C^{1/2}GC^{1/2}\) on this span, formula (3) becomes \(\mathbf x^{\mathsf T}B\mathbf x/\operatorname{tr}B\), bounded above by \(\|\mathbf x\|^2\) for PSD \(B\). Equality holds for the rank-one matrix pointing along \(\mathbf x\). Such a Gram is realized by the earlier exact polynomial ODE calibration. Consequently the sharp universal worst squared loss under (3) is
\[
 \sup_{G\succeq0:\ \operatorname{tr}(GC)>0}\ell_G(\mathbf r)
 =\mathbf r^{\mathsf T}C^+\mathbf r,
 \tag{6}
\]
where \(C^+\) denotes the inverse on the reference span (the pseudoinverse in the full space). The ratio definition proves its coordinate invariance even when the ambient matrix is singular. If \(\mathbf r\notin S\), the corresponding supremum is unbounded: a rank-one problem can see the component outside the reference span while its loss on the reference methods tends to zero.

A uniform unit-vector direction in whitened coordinates has RMS squared loss \(\mathbf r^{\mathsf T}C^+\mathbf r/d\) because its second moment is \(I/d\). In this fully isotropic model, RMS and worst-case scores therefore have exactly the same ranking. The scalar in (6) is a leverage score relative to the reference family. It rewards centrality in the chosen reference panel, **not** necessarily accuracy on real ODEs.

For a reference member, (6) equals \(k\) times its diagonal entry in the orthogonal projector onto the column span of the matrix of reference residuals (rows are methods); it ranges between zero and \(k\), and its sum over the panel is \(kd\). If the panel has a common linear functional of its residuals equal to one, this projector splits into the constant direction and the centered residual span. Hence the uncentered value is one plus the corresponding centered leverage value. Both the ERK4 and the matched ERK5 panels have this property. Exact nonorthogonal-coordinate and rank-one sharpness checks are included.

## 3. Held-out workload score comparisons

Construct normalized principal loss vectors (3) on the same 48 atlas formulations, two prior states each, excluding the earlier alias controls. No solution trajectory or RK step is rerun. The ERK4 principal losses come from the previously computed independent elementary differentials; the ERK5 losses use the earlier trace-normalized Gram cache and exact rational matched tableaux. The all-zero principal-error affine control is omitted from normalization at \(\alpha=1/720\). All methods tie there at the finite steps. The corresponding affine control at ERK4 and \(\alpha=1/1000\) has nonzero but identical errors.

For each held-out application domain, train scores on the other domains using only principal losses, not measured finite-step error labels. Aggregate RMS equally over the pre-existing broad domains and then models and states. The worst score is the maximum over training states. Compare predicted scalar rankings against the independently measured finite-step truncation errors at the held-out states. The target pair differences below the numerical tie tolerance are ignored; predictor ties score half. The eight methods within each ERK5 panel are related constructions, not eight independent method families.

The fine-mesh result (12 broad application domains) is:

| Predictor | ERK4 | Matched ERK5 \(\alpha=1/720\) | Matched ERK5 \(\alpha=1/1000\) |
|--|--:|--:|--:|
| Relative maximum | .500 | .853 | .788 |
| Relative L2 | .554 | .855 | .793 |
| Conventional L2 | .549 | .853 | .795 |
| Recursive-tree RMS | .552 | .853 | .795 |
| Panel-normalized mean RMS | .459 | .844 | .787 |
| Panel-normalized worst | .527 | .693 | .680 |
| Worst over all PSD Grams (leverage) | .531 | .506 | .505 |

These are pair-order concordances averaged equally by domain. A second check uses the 21 finer pre-existing domain labels. The panel-normalized mean ranks .494/.845/.727 there; the worst ranks .514/.689/.658. Thus different declared aggregation units affect results; no new static score is robustly superior. The exact all-geometry leverage bound does particularly poorly on the two matched p5 panels, despite being invariant and mathematically sharp. It chooses parameter \(u=4/5\), a central rather than accurate member of both samples. The ERK4 leverage selects the relative lexicographic optimum.

The numerical normalization machinery also evaluates mean normalized regret, mean ranks, centered unit-contrast means, and conventional versus relative trace normalization. These are different task objectives rather than an invitation to pick the best observed metric after the fact. The receipts preserve every considered alternative and its held-out selection losses. In this narrow same-polynomial ERK4 panel the unsigned norms are only moderately above chance; no principled normalization alone eliminates conflicting application directions.

### A robust guarantee and its observed scope

Let \(\mathbf x_G=(\ell_G(\mathbf r_i))_{i=1}^k\) be the panel's normalized squared-loss signature. It has nonnegative entries with mean one. If a new signature \(\mathbf x\) belongs to the convex hull of training signatures, the training componentwise extrema bound every normalized loss on the new problem. More generally set
\[
 \delta\coloneqq\inf_{\mathbf z\in\operatorname{conv}\{\mathbf x_G\}_{G\ {\rm training}}}
             \|\mathbf x-\mathbf z\|_\infty .
\]
Every component satisfies \(x_i\le\max_{G\ {\rm training}}(\mathbf x_G)_i+\delta\), and the corresponding lower bound. This is invariant under residual-coordinate normalization and candidate relabeling. The distance is a sharp uniform approximation error in normalized comparison losses on the specified panel. Its LP dual is the support-function separation over dual vectors of L1 norm at most one. The companion replay checks primal feasible upper and independent dual feasible lower bounds; this is numerical geometry of the already computed principal losses, not a certified analytic flow bound.

Across 12 held-out broad domains, the median, 90th percentile, and maximum distances are:

| Panel | Median | 90th percentile | Maximum |
|--|--:|--:|--:|
| ERK4 | .000128 | .1231 | 1.789 |
| ERK5 \(1/720\) | .00807 | .1558 | 1.078 |
| ERK5 \(1/1000\) | .01477 | .1631 | .6833 |

Maximum LP dual gap is \(3.1\cdot10^{-8}\). Many unseen states are near the observed comparison hull; some directions are substantially absent. Thus low effective rank is not a guarantee that a sample's worst-case loss envelope contains every new problem.

A risk-sensitive objective can nevertheless help its own target even if not an optimal average ranking. At ERK4, choosing the training minimizer of (5) rather than (4) reduces the maximum held-out normalized squared regret (loss minus best loss in the same held-out cell) from 1.770 to .792, and the mean over domains of their worst regrets from .480 to .370. The full-geometry leverage choice has maximum .881 and mean domain-worst .346. These are measured finite-step regrets, not certified future guarantees. At both matched p5 blocks the RMS and worst selectors coincide for these holdouts, so no such improvement occurs. This is a concrete reason to specify whether RMS or minimax matters, rather than choosing one as a universal accuracy notion.

## 4. A few dominant signed comparison directions, not a few universal rankings

Subtract the mean of a problem's squared-loss signature across methods and divide by its Euclidean norm, ignoring constant signatures. This retains relative loss differences up to uniform positive scale; it is invariant under additions of a common error contribution and under the residual-coordinate changes above. The resulting unit vector lies in the method-comparison space perpendicular to the constant vector.

Compute the covariance of these directions (equal broad domains, models, and then states). Compare the fraction of centered covariance explained by its leading eigenvectors:

| Panel | Exact finite comparison dimension | First two explained | First three explained |
|--|--:|--:|--:|
| ERK4 | 7 | 96.69% | 99.73% |
| Matched ERK5 \(1/720\) | 4 | 95.69% | 99.02% |
| Matched ERK5 \(1/1000\) | 4 | 93.31% | 99.01% |

This is a finite-panel geometry concentration, not an exact low rank identity or an estimate for all ODEs. The earlier exact continuous family dimensions are larger or equal.

There is also a simple predeclared subspace, independent of empirical geometry: the span of centered signed residual coordinate columns on the chosen panel (dimension four at ERK4, two at either matched ERK5). At ERK4 this captures 99.9585% of average squared principal comparison direction and at least 98.22% on every sampled state. Projection onto the two clock columns alone captures 93.9% on average but merely 2.5% at the worst sampled state. At the matched ERK5 panels the signed residual span equals the two clock columns; it captures 83.4% and 84.2% on average. This is consistent with the expansion of squared loss into common error, a term linear in the variable signed residuals, and a term quadratic in them. It does not assert that all quadratic effects are small on every possible tableau.

For a stronger transfer check, learn low-dimensional subspaces of unit comparison directions on all but one broad application domain; project the **known held-out principal loss direction** onto them. Report fraction of its squared norm captured and rank agreement of the projected direction with actual finite-step fine-mesh errors:

| Panel | Axes | Mean energy | Worst-state energy | Fine pair rank |
|--|--:|--:|--:|--:|
| ERK4 | learned 2 | .9531 | .0408 | .9474 |
| ERK4 | learned 3 | .9956 | .8484 | .9735 |
| ERK4 | fixed 4 signed residual span | .9996 | .9822 | .9857 |
| ERK5 \(1/720\) | learned 2 | .9730 | .6830 | .9239 |
| ERK5 \(1/720\) | learned 3 | .9973 | .9403 | .9475 |
| ERK5 \(1/1000\) | learned 2 | .9549 | .3482 | .9103 |
| ERK5 \(1/1000\) | learned 3 | .9948 | .9051 | .9712 |

The full signed principal predictions rank .9902/.9806/.9957 respectively on these informative frames. The learned basis is fit only to principal comparison geometry, not finite-step error labels, but projection uses the held-out problem's direction. **It is not a universal predictor for an unknown ODE.** It quantifies how many independent directions a problem-specific scorecard needs. Three directions often suffice on this sample; two can fail badly for an unseen subtype. For fixed-stage families, preserving signed residual coordinates is preferable to accumulating many differently weighted unsigned norms.

## 5. Exact orthogonally invariant Gaussian RMS in finite dimension

A different mathematically principled RMS reference class uses the earlier isotropic derivative-jet model. In dimension \(d\), take independent centered Gaussian tensors \(D^j f\) at a point, symmetric in their input indices, with covariance
\[
 \mathbb E[(D^j f)_{i;\mathbf a}(D^j f)_{i';\mathbf a'}]
 =\delta_{ii'}d^{-j}
   \sum_{\pi\in S_j}\prod_{\nu=1}^j\delta_{a_\nu,a'_{\pi(\nu)}}.
 \tag{7}
\]
This distribution is invariant under orthogonal state-coordinate transformations for the chosen Euclidean metric. Its normalization and independence assumptions are explicit: it is not a universal physical distribution of derivatives. Taylor polynomial vector fields can realize any such finite jet.

For trees \(t,u\) of the same order \(n\), define
\(G_d(t,u)=\mathbb E[F_t^i F_u^i]\) for a fixed output coordinate \(i\). By isotropy this is also the expectation of the dot product divided by dimension. There is an exact, finite polynomial formula
\[
 G_d(t,u)=\sum_{j=0}^{n-1}\frac{c_{t,u,j}}{d^j},
 \qquad c_{t,u,j}\in\mathbb N .
 \tag{8}
\]
To prove it, label the vertices of the two trees by their output component indices and fix both root colors to the same index \(i\). Apply Wick's formula, pairing vertices only with others of equal arity because distinct derivative tensors are independent. For each pair of arity \(k\), choose one of the \(k!\) permutations in (7), identify their output colors, and identify their matched child colors. Across all pairs the covariance factors contribute \(d^{-(n-1)}\), since the sum of all arities of the two trees is \(2(n-1)\).

If the resulting color identifications have \(c\) equivalence classes, all but the fixed root class are summed freely. Their contribution is \(d^{c-1-(n-1)}=d^{c-n}\). Pairing the 2n vertices already identifies at least n colors, so \(1\le c\le n\). Count each pairing/permutation with \(j=n-c\), proving (8). Finite dimension therefore gives an exact **signed** expected squared principal error, namely \(\mathbf e^{\mathsf T}G_d\mathbf e\), where \(e_t=r_t/(t!\sigma(t))\). This is an RMS per coordinate under the specified model, not its worst-case derivative norm.

The term at \(j=0\) requires pairing the roots and matching children without additional identifications: it counts rooted-tree isomorphisms, so \(c_{t,u,0}=\delta_{tu}\sigma(t)\). This recovers the previous high-dimensional symmetry-weighted norm. At dimension one, an elementary differential is just the monomial in scalar derivatives indexed by the tree's vertex-arity counts. Distinct such monomials are linearly independent in Gaussian L2, while trees sharing an arity profile have exactly the same monomial. Positive arities partition \(n-1\), and all such partitions are realizable as tree out-degree counts (induct by attaching a leaf to a previously decremented positive degree). Hence the scalar Gram's rank is the number of integer partitions of \(n-1\).

The exact Wick replay at grades five and six confirms every leading and scalar coefficient identity, finds respectively 8 and 33 nonzero off-diagonal pairs, scalar ranks 5 and 7, and full ranks 9 and 20 at tested integer dimensions 2,3,4,8. Individual matrices of coefficients in (8) need not be PSD. For example, take the two order-five shapes whose root is respectively ternary with a unary child, and unary with a ternary child. In conventional residual coordinates choose \(e_t=1,e_u=-1\), others zero. The expected squared principal error is exactly
\[
 8+52/d+76/d^2-40/d^3-96/d^4 .
\]
It vanishes at dimension one and is positive at dimension two, with limit eight as dimension goes to infinity. The opposite-signed errors cancel exactly for every scalar field, but not for general vector fields. In particular the dimension-correction coefficients cannot themselves be treated as nonnegative independent error measures.

Test these RMS scores directly on the prior panels, without fitting a reference dimension to the observed errors. At ERK4 the fine-mesh rank for fixed \(d=1,2,3,4,8,\infty\) ranges .546--.559 (best finite values slightly above relative L2 .554). On the autonomous subset, using the actual problem's dimension as the specified reference parameter gives .582, rather than .556 for relative L2. The matched p5 panels are essentially unchanged (<.003 differences) or slightly worse than the leading diagonal/static alternatives. This is not a robust new scalar ranking. Actual derivative scales, anisotropy and inter-derivative structure matter. In particular, treating dimension itself as an intrinsic parameter would give different reference models after merely adjoining passive duplicate variables; it is not a representation-invariant method property.

## 6. Summary and replay

These results clarify several distinct issues:

- Conventional and relative residual norms answer exact algebraic/calibration questions; their optimizers are meaningful.
- Signed Gram contraction retains how errors interfere on an actual problem. The restricted family may have much fewer useful empirical comparison directions than the full tree space, but no scalar gives all orderings.
- Panel-normalized RMS and worst-case losses provide basis-independent conditional objectives given a declared reference panel and workload. They avoid arbitrary tree weights, not the unavoidable choice of workload and risk criterion.
- Universal isotropic or worst-case reference models yield provable norm formulas; robust empirical performance must still be tested. Here neither the leverage score nor the finite-dimensional Gaussian RMS justifies a new universal default.
- This is consistent with the separate noncompactness results: near-zero residuals in a stage-constrained variety need not be attained without controlling coefficient growth. Algebraic approximation and real numerical accuracy are different objectives.

Reproduction requires Python, SymPy, NumPy/SciPy, gmpy2, and the earlier packet inputs. No fresh trajectories are run. Set RK_RELATIVE_OPTIMA to the earlier exact relative optimizer directory; RK4_EMPIRICAL to its empirical replay directory (with generated tables.json and local-results.json.gz); RK_ATLAS to the prior atlas (with matched-individual-errors.json.gz); RK_COVERAGE to the prior coverage directory with generated atlas-grams.npz; RK_FINITE_STEP and RK_TABLES to the prior hierarchy and tableau inventory directories if not in the default lane layout.

    python family_space.py > family-space.txt
    python panel_rank.py > panel-rank.txt
    python heldout.py > heldout-broad.txt
    RK_DOMAIN_STRATUM=domain python heldout.py > heldout-fine.txt
    python compression.py > compression.txt
    python envelopes.py > envelopes.txt
    python gaussian_gram.py > gaussian-gram.txt
    python gaussian_test.py > gaussian-test.txt

The scripts verify exact rational rank and Gaussian combinatorics and the numerical projection/LP checks described above. Large generated JSON is not needed in the durable packet; the compact receipts preserve all numerical comparisons. These are mathematical derivations and numerical evidence, not new Lean formalizations or empirical population guarantees.
