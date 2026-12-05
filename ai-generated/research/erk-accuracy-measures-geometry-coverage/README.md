# Geometric coverage of a broad RK application benchmark

**Conclusion.** The number of equation names, dimensions, initial states or parameter settings does not measure benchmark diversity. We can quantify one important part of diversity, *potential principal truncation-error geometry*, continuously and without selecting a clustering threshold or fitting weights to RK error observations. The first 50-formulation application atlas gives substantially greater such coverage than the earlier seven polynomial model families. Different starting states can also matter, whereas equivalent unit changes and repeated coordinates provably add no coverage. A finite sampled grid is not a certificate for all continuous-time states or all workloads.

## 1. Problem-side geometry and redundancy

Fix the order $p$, let $n=p+1$, and use the relative principal residual coordinates

$$
r_t\coloneqq t!\,\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)-1\qquad (|t|=n).
\tag{1}
$$

For a given problem and state, let $L$ have columns $F_t/(t!\sigma(t))$, where $F_t$ is the elementary differential, and incorporate the physically stipulated state norm into its rows. The exact leading local error coefficient is $L\mathbf r$. Its squared error, normalized by the sum of squared column norms, is

$$
\mathbf r^{\mathsf T}Q\mathbf r,
\qquad Q\coloneqq\frac{L^{\mathsf T}L}{\operatorname{tr}(L^{\mathsf T}L)} .
\tag{2}
$$

Only states with a nonzero principal-jet matrix $L$ are relevant for this normalization. The symmetric principal-error matrix $Q$ is positive semidefinite with trace one. Let $m$ denote the number of trees of order $n$, not the state dimension.

Given an existing collection $\mathcal S$ of such forms, define the redundancy diagnostic

$$
\delta(Q\mid\mathcal S)\coloneqq
\min_{P\in\operatorname{conv}\mathcal S}\|Q-P\|_F .
\tag{3}
$$

Here $\|\cdot\|_F$ is the Frobenius norm on the specified relative-tree coordinates. No minimum novelty threshold is stipulated. If $Q$ is a convex combination of prior forms, every normalized principal squared error on the new problem is the same convex combination of the prior normalized errors, for every tableau. In particular, adding it does not change any error ordering unanimous over the old problems, or any extrema of these normalized losses. Duplicate forms and convex interpolations between prior forms have precisely zero novelty.

The qualitative membership test is independent even of the choice of norm: after trace normalization, convex-hull membership is equivalent to nonnegative-cone membership of the original unnormalized principal-error matrices. This property is invariant under a common invertible change of residual coordinates with appropriate normalization. The quantitative Frobenius distance does depend on the chosen coordinates. Its isotropic interpretation is exact: for $\mathbf u$ uniformly distributed on the unit sphere of the relative residual space, trace equality gives

$$
\mathbb E[(\mathbf u^{\mathsf T}(Q-P)\mathbf u)^2]
=\frac{2\|Q-P\|_F^2}{m(m+2)}.
\tag{4}
$$

This follows by the fourth-moment formula for the uniform sphere (or normalized rotation-invariant Gaussian). It is a geometric model, not a claim that real RK residuals have an isotropic probability distribution.

Convex-hull membership is also an exact criterion for a stronger sense of redundancy across arbitrary finite ensembles of principal residuals. If $Q$ lies outside the compact hull, some symmetric matrix $H$ strictly separates it from the hull by the trace pairing. Add a multiple of the identity to $H$ to make it positive semidefinite; all forms have trace one so the separation is unchanged. The resulting matrix is a finite sum of outer products of residual vectors. Thus some ensemble of residual vectors has a larger mean normalized principal error on $Q$ than on every old form (possibly reversing the separation). Strictness permits rational approximations to the vectors. The previous finite-stage construction realizes arbitrary finite rational principal residual profiles while preserving lower order conditions, so this argument applies even to actual sufficiently-many-stage tableaux. It does not assert that restricted-stage families realize all directions.

### What does novelty imply for an actual pair of methods?

For a closest convex-hull element $P$, the difference in normalized principal loss satisfies

$$
\begin{aligned}
|\mathbf r^{\mathsf T}(Q-P)\mathbf r|&\le\delta\|\mathbf r\|_2^2,\\
|\langle Q-P,\mathbf r\mathbf r^{\mathsf T}-\mathbf s\mathbf s^{\mathsf T}\rangle_F|
&\le\delta\|\mathbf r\mathbf r^{\mathsf T}-\mathbf s\mathbf s^{\mathsf T}\|_F .
\end{aligned}
\tag{5}
$$

These are simply Cauchy–Schwarz. In particular, if the projected ranking has a strict margin greater than the second right-hand side, then its actual ranking on $Q$ must agree. This gives a deterministic interpretation of a small geometric holdout gap rather than merely a visual similarity.

## 2. Two effective coverage counts

The same convex projection supplies two continuous, duplication-invariant summaries:

$$
\begin{aligned}
N_{\rm vis}(\mathcal S)&\coloneqq
\left(\min_{w_i\ge0,\ \sum_iw_i=1}
\left\|\sum_iw_iQ_i\right\|_F^2\right)^{-1},\\
N_{\rm shape}(\mathcal S)&\coloneqq
\left(\min_{w_i\ge0,\ \sum_iw_i=1}
\left\|\sum_iw_i\frac{Q_i}{\|Q_i\|_F}\right\|_F^2\right)^{-1}.
\end{aligned}
\tag{6}
$$

The first is the largest participation-ratio effective rank of detectable residual directions obtainable by mixing the available problem forms. The second measures distinct principal-error **shapes**, regardless of each form's own rank. If all $Q_i=I/m$, the first is $m$ and the second is one, correctly distinguishing coverage of residual directions from diversity of problem geometries. For two normalized shapes whose cosine is $c$, the second equals $2/(1+c)$; for $k$ pairwise orthogonal shapes it equals $k$. Both increase monotonically when enlarging the collection, lie in $[1,m]$, and require no manual cluster labels or fitted activation weights. The weights in (6) solve a convex mathematical design problem, not a model of frequency in practice.

For completeness, the second count is also exactly unchanged by adding a form already in the nonnegative cone of the original forms. Write each original unit-Frobenius form as $U_i$, and let $V$ be their convex hull's point nearest zero. Minimality gives $\langle V,U_i\rangle\ge\|V\|_F^2$ for every original $i$. Any new unit-Frobenius form from that cone is $U=(\sum_i a_i U_i)/\|\sum_i a_i U_i\|_F$, with $a_i\ge0$. The triangle inequality gives $\langle V,U\rangle\ge\|V\|_F^2$, so $V$ is still the nearest point in the enlarged hull. Both counts are likewise unaffected by literal duplicates and independent of their order. Since positive semidefinite forms have pairwise nonnegative inner products, replacing each $U_i$ by $Q_i$ cannot increase a mixture's norm, so $N_{\rm vis}\ge N_{\rm shape}$. The bound by $m$ follows from trace-one normalization, and for unit-Frobenius forms from trace at least one.

A collection's directed hull coverage gap relative to a candidate catalog is the maximum of (3) over that catalog. Convexity of distance implies the same maximum over its entire convex hull. Thus it decreases monotonically while adding cases. Pick the family with the greatest remaining gap if selecting the next most informative family; retain the full curve rather than stipulating a numerical case quota. A zero gap covers this particular catalog's principal geometry, not all mathematical or applied problems.

**Numerical certificates.** For candidate projection residual $v=\sum_i w_i(X_i-Q)$, its norm is an upper bound on the distance. A lower bound is

$$
\max(0,\ \min_i\langle v,X_i-Q\rangle_F/\|v\|_F),
\tag{7}
$$

where $v\ne0$. Every convex combination has at least the indicated component in the direction of $v$. At the exact closest point the upper and lower bounds agree. The implementation checks this primal–dual gap on every optimization; it does not convert it into an arbitrary scientific novelty cutoff. Column generation allows dense path grids without using every time point as an independent statistical observation.

## 3. Dimension, units and trajectories

An invertible affine state change together with a uniform time rescaling transforms an elementary differential of order $n$ by the corresponding state-linear map and a common factor. Thus (2) is invariant when the state metric is transformed consistently. A direct sum of independent systems gives a Gram matrix equal to the sum of their Gram matrices, with the block-diagonal metric. After trace normalization it is a convex mixture of the original two forms. Repetition and dimension inflation alone therefore leave both counts unchanged. These identities are checked over the rationals for several orders using nontrivial quadratic fields, coordinate scaling by $(32,1/8)$ and time scaling by $7/3$.

Dimension can legitimately matter if new couplings alter the dynamics, but it should not count merely by having additional coordinates. Affine reductions, passive copies and equivalent unit conversions are representation/range controls. Nonlinear coordinate changes need not commute with RK stages, so they can be legitimate numerical representations of the same application without becoming new independent physical mechanisms.

For a problem over a time interval, define its instantaneous forms where the principal jet is nonzero. There are at least three different questions, which should not be conflated:

1. The initial form describes just the initial differential structure.
2. The normalized time-integrated squared loss has form $\int L(t)^{\mathsf T}L(t)dt/\int\|L(t)\|_F^2dt$. It weights the states with large principal-error amplitude naturally. Equal-time averaging of the already normalized forms instead describes average *shape* and can give substantial weight to small-amplitude states.
3. The convex hull of the entire path's normalized forms describes potential geometries encountered, without a frequency weighting. It is the appropriate geometric coverage question if every encountered mechanism matters.

Uniform time rescaling and consistent state units preserve these normalized constructions. For a continuous nonzero jet along a compact trajectory interval, the forms and their unit-Frobenius normalizations are continuous. Meshes becoming dense then approximate their image in Hausdorff distance, as do the hulls; nearest-point distances to zero and all candidate hull distances converge. This proves a mathematical continuum limit, but a finite reference grid—even a fine one—is not itself a proof of coverage. At vanishing trace the normalized form is undefined: exclude those points from this shape analysis, preserve the zero-error fact in a different record, or study the closure of the nonzero form image.

## 4. Existing trajectory pilot

We did not rerun any tableau trajectory. From the cached independently validated high-precision trajectory references, we computed principal derivative matrices at orders 5–8 for 15 polynomial cases, nested within seven physical equation families. Exact rational initial derivatives agree with the separate batched floating-point implementation to relative discrepancy $2.03\times10^{-16}$. The component metric undoes the known unit-change control.

| order | initial $N_{\rm vis}$ / $N_{\rm shape}$ | long-interval RMS form | long-interval equal-time shape form |
|---:|---:|---:|---:|
| 5 | 3.539 / 3.035 | 4.150 / 2.847 | 5.054 / 2.295 |
| 6 | 4.350 / 3.493 | 5.472 / 3.183 | 7.621 / 2.598 |
| 7 | 4.940 / 3.932 | 6.560 / 3.440 | 9.200 / 2.757 |
| 8 | 5.839 / 4.247 | 7.900 / 3.837 | 12.534 / 2.892 |

The higher effective residual rank of a time-averaged form does **not** mean more distinct problem shapes; averaging erases local extremes. For order five, taking the complete 1,967 cached instantaneous forms raises the counts to 7.808 / 5.651; the nested half-grid gives 7.598 / 5.507. Individual moving states can be far from even the entire initial hull (one transient gives $\delta=.994$); using only the per-problem long-interval RMS summaries still misses some local forms ($\delta=.974$ in that transient). The scale is absolute Frobenius distance between trace-one matrices, with diameter $\sqrt{2}$.

The sampled convergence checks matter: across 240 case/order/integration-mode comparisons, the median fine/coarse Gram difference is .000473 but the maximum is .0942 on a quickly changing compartment trajectory. The coarse hull fails to cover one omitted local fine-grid form by distance .472. The reported full-grid capacities are therefore a numerical pilot on these sampled states, not certified continuous-time capacities. Both affine transport cascades share exactly the chain projector regardless of dimension; the unit-scaled control agrees geometrically with its physical-unit counterpart. But genuinely different initial regimes and later states often expose substantial nonchain structure. The distinction between exact affine equivalence and real regime coverage is important.

## 5. Independent application atlas

The higher-order benchmark worker supplied 50 manuscript-traced formulations, including known alias controls, 49 duplicate-group labels within the atlas, and 22 application-domain labels. One alias is associated with a previously used model; the number 49 is **not** a claim of 49 independent new scientific mechanisms. Use the source catalog and the nested labels when counting methods, model families and state regimes separately.

The general derivative replay in this packet works for the independently specified scalar-expression equations, including smooth rational, polynomial and trigonometric functions and clock-augmented nonautonomous systems. For $k$ directional arguments, compute the coefficient of $\epsilon_1\cdots\epsilon_k$ in $f(y+\sum_i\epsilon_i v_i)$ in the commutative algebra $\epsilon_i^2=0$. This coefficient is exactly the mixed derivative $D^kf[v_1,\ldots,v_k]$; the $k!$ Taylor denominator cancels the permutation count. Recursion gives each elementary differential. Independent MPFR univariate time Taylor coefficients from the atlas verify the sums over all elementary differentials weighted by $1/(t!\sigma(t))$. The maximum discrepancy relative to the sum of contribution norms for the 100 state records (orders five and eight) is $1.10\times10^{-14}$. This is a numerical cross-check, not interval arithmetic; exact polynomial mixed-jet computations are a separate check.

| problem-form collection | fifth order $N_{\rm vis}$ / $N_{\rm shape}$ | eighth order |
|---|---:|---:|
| previous 15 initial polynomial forms | 3.539 / 3.035 | 5.839 / 4.247 |
| atlas 50 initial forms | 11.341 / 8.558 | 31.633 / 22.485 |
| atlas 50 independently supplied later local states | 11.382 / 8.720 | 30.841 / 21.746 |
| atlas both states | 11.926 / 9.160 | 33.151 / 23.689 |
| previous initial forms plus atlas both states | 12.160 / 9.412 | 34.172 / 24.386 |

These counts are mathematical geometry diagnostics, not claims that these cases account for a given percentage of real applications. The number of possible truncation geometries can exceed the number of empirically dominant accuracy factors among a particular small tableau ensemble. Actual tableaux may explore only part of the possible residual directions. Finite-step error, stability, dynamics after many steps and floating-point effects add further constraints. A small geometry gap does not justify deleting a distinct applied mechanism whose other errors differ.

**State-regime test.** Median cosine between the initial and second sampled forms is .988 at order five and .977 at order eight, but the minimums are .152 and .163. For example, a later configuration-dependent-inertia case lies distance .759 outside the hull of *all* atlas initial forms, and a later gradient optimization state lies .811 outside it. This supplies concrete grounds for retaining meaningful regimes even if the underlying equation formula has not changed.

**Family and application-domain holdout.** Remove the entire family (or the entire domain), then project every held-out state onto the hull of the remaining states. At order five, the largest family gaps include planar point vortex dynamics (.929), Rosenbrock gradient flow (.829), configuration-dependent inertia (.781), accelerated optimization (.770) and Lane–Emden (.737). Near-redundant principal shapes include the tested local OU-moment form (.017) and Gray–Scott form (.012), which still have other legitimate application and dynamical distinctions. Largest domain gaps include fluid dynamics (.929), computational mathematics (.835), structural mechanics (.790) and stellar structure (.737). There is no arbitrary pass/fail novelty cutoff. The maximum primal–dual distance gap in these grade-six holdouts was below $4.6\times10^{-15}$ numerically.

**Use of the geometry in method comparisons.** Using the actual 26 higher-order rational tableaux, calculate normalized principal quadratic losses from (2). No observed numerical errors enter the hull projection. For twelve p5 tableaux, compare only different construction families (65 pairs) on each of 100 held-out states; the projected form gives the same principal-error ranking on 6,138 of 6,500 comparisons in family holdout, and 6,136 in whole-domain holdout. The conservative inequality (5) certifies the projected ranking on 897 comparisons in each experiment, all satisfied. The even more conservative certificate based only on unanimity of all old forms and a worst-case margin did not certify any of these comparisons. For four p8 tableaux there are only six between-family pairs: 482/600 comparisons agree in either holdout and 30 have the deterministic-margin certificate. These are tests of transfer of *principal* loss forms, not validations of finite-step ODE solves or confidence intervals for independent samples. The full family-holdout distance and method-pair receipt is reproducible.

## 6. Recommended use

Keep model mechanisms and provenance as the primary inclusion criterion. Use (3)–(6) as secondary continuous coverage checks, report family and state regimes separately, and investigate large uncovered shapes. Do not optimize the ODE collection merely to maximize these counts: this would create an artificial population dominated by principle-isolating stress cases. Do not drop affine cases with different nonnormality, conditioning, oscillatory spectrum, or stiffness merely because their grade-$n$ chain geometry coincides. The geometry diagnoses principal truncation only. Continue independent finite-step, arithmetic and quantization investigations with the broader application inventory.

## Reproduction

Use the previous finite-step/tree-geometry packet (`hierarchy.py`, `jet_fingerprint.py`) as sibling directory named `finite-step` or `erk-accuracy-measures-linear-remainder-and-branch-geometry`. Use the high-order trajectory and application-atlas benchmark packages as inputs. Where the trajectory's high-precision cache is not included, regenerate it using that package's original `trajectory.py truth`; no tableau trajectories are needed. The atlas `catalog.json`, `jet.py` and `states.json` supply the independently specified equations and reference local states. The state generator itself belongs to that benchmark, not this packet.

```sh
python coverage.py
python invariance.py
python path_coverage.py HIGHER_ORDER_BENCHMARK_DIRECTORY
python atlas_coverage.py APPLICATION_ATLAS_DIRECTORY
python holdout_transfer.py HIGHER_ORDER_BENCHMARK_DIRECTORY APPLICATION_ATLAS_DIRECTORY
python principal_atlas.py HIGHER_ORDER_BENCHMARK_DIRECTORY APPLICATION_ATLAS_DIRECTORY
```

The generated Gram matrices, full JSON diagnostics and per-tableau principal results are reproducible and need not be stored as duplicated large files. The text receipts and source-input hashes identify the tested snapshot. Numerical optimization is checked by projection bounds; state and mixed-jet checks are as described above. No Lean theorem or stage-count change is claimed.

The public atlas jet.py differs from the original source snapshot only in terminal whitespace. Regenerate atlas states with its state_points.py. Independent replay reproduced path, atlas numerical, transfer and principal receipts.
