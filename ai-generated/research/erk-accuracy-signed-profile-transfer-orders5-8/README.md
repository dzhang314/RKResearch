# Signed residual dimensions and independent-source transfer, orders five through eight

This packet asks whether a small signed descriptor of the principal local error, or a scalar magnitude derived from it, transfers to new methods and new application domains. It reuses every existing numerical RK error observation. No additional RK steps, reference-flow integrations, method constructions, or structural-census credits are claimed.

## 1. Inputs and scope

The exact rational inventory is the existing 26-tableau benchmark: twelve order-five, six order-six, four order-seven and four order-eight ERK formulae. Eighteen are literature formulae, and eight are extrapolation controls. Method families, rather than individual rows of repeated formulae, are the units of method holdout. Different orders are never compared by their raw error magnitudes.

The earlier 48-formulation application atlas (96 stored states) supplies training geometry. We omit its two declared alias entries. The external validation comprises the previously computed Earth, spatial and structural-gap models. The noncommuting matrix square-root flow (continuous-Newton lineage) and Kaldor investment model (collision under the existing conservative analytic signature) are excluded. The remaining 45 external initial states have complete actual local errors from the earlier experiments, at the original step H and H/2. The last twelve separately sourced formulations from the independent order-four holdout supply additional principal-geometry checks only, not actual higher-order numerical errors. Thus twenty-six formulae are compared with 45 genuinely external cached workloads, and the principal geometry is checked on 57 workloads total. No state, grid, precision or coordinate replica is counted as a new model.

The mixed directional derivatives are computed with the existing safe arithmetic DSL. Each order's sum of exact tree/Taylor coefficients is checked independently. Maximum norm-scaled disagreement is 6.303e-14 on the 57 holdouts. The prior atlas had saved full normalized Gram matrices at p=5 and p=8; the missing p=6 and p=7 derivative maps are reconstructed at its **already stored states**, with maximum independent Taylor discrepancy 8.173e-15. We check those against the earlier separately stored principal magnitudes. The external local error cache contains no reference-floor flags. All 1,482 principal state/method magnitudes are resolved, including six structural zeros for two methods with increased linear order.

## 2. Exact signed descriptor and its scalar quotient

For each tree of order p+1 write

\[
r_t\coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1,\qquad
e_t\coloneqq\frac{r_t}{t!\,\sigma(t)}.
\]

The principal local error coefficient vector is the contraction of the signed conventional residuals \(e_t\) with the elementary differentials. Conventional and relative normalization differ by an invertible positive diagonal matrix and hence have the same exact linear rank. Their Euclidean PCA spectra need not agree.

The following dimensions are computed by **exact rational elimination** on the actual benchmark tables, not estimated via a numerical singular-value cutoff. The centered rank uses differences from the first residual vector, and so bounds the possible affine dimension of this particular sampled family.

| Order | Tree count | Methods/families | Signed rank | Centered signed rank | Scalar quotient dimension | Scalar quotient rank |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 20 | 12/11 | 10 | 10 | 7 | 7 |
| 6 | 48 | 6/6 | 6 | 5 | 11 | 6 |
| 7 | 115 | 4/4 | 4 | 3 | 15 | 4 |
| 8 | 286 | 4/4 | 4 | 3 | 22 | 4 |

The higher-order panels are small and mostly attain their maximum possible sample rank. This is **not a universal dimension theorem** for high-order RK methods. Within published methods, the first two rank columns are respectively 8/8, 4/3, 2/1, 2/1. Fixed stage-budget groups generally have full available affine rank: order five with 6,7,8 stages has centered rank 2,2,3; order six with eight stages has rank 2; order seven and eight with thirteen stages each has rank 1. Exact pivot trees, every budget group and exact-stability-polynomial group, and normalized/raw profile spectra are retained.

### A canonical signed compression for scalar autonomous ODEs

Let \(\nu_j(t)\) denote the number of vertices of out-degree j. On the scalar autonomous equation \(y'=f(y)\), the elementary differential is

\[
F_t(y)=\prod_{j\ge0}\left(f^{(j)}(y)\right)^{\nu_j(t)} .
\]

Indeed, each vertex contributes the derivative whose order is its number of children; all products are scalar. Thus every tree with the same out-degree count vector has the same elementary differential. The exact signed scalar signature consists of

\[
D_{\nu}\coloneqq\sum_{t:\nu(t)=\nu} e_t .
\]

The positive out-degrees partition p; the remaining vertices are leaves. To realize any partition, start with a leaf and successively turn one existing leaf into a vertex with the next specified positive number of children. A leaf remains available at each step. The derivative jets of a scalar polynomial at a fixed point can be prescribed independently, so distinct degree-profile monomials are linearly independent as functions of those jets. Thus the scalar-quotient dimension is the number of integer partitions of p, as in the table. This quotient agrees with the scalar specialization established in the earlier family-space analysis. The Euclidean-orthogonal lift of the signature into tree coordinates replaces each coefficient in a class by its class average. Write this lift as P e. Then P e and e have identical contraction on every scalar autonomous ODE. The difference (I−P)e records information invisible to this scalar test class, but potentially important in vector systems. This is a fixed combinatorial compression, not an empirically chosen grouping.

All three autonomous scalar workload maps give equality of conventional elementary-differential columns with common arity profile, with worst observed relative discrepancy below 9e-17. The same compression is exact on the three purely chain-visible workload maps. But the three autonomous scalar IVPs alone do not establish behavior on arbitrary ODEs. On 39 vector/time-dependent models, principal contraction using P e progressively loses information at higher order.

For example, the retained conventional Euclidean residual energy of P e is only .0399 and .0310 for the two order-six Dormand–Prince/Verner methods, and only about .009 each for the two published order-eight formulae. An unrestricted vector-field error score cannot silently identify every tree with others of the same degree profile.

## 3. No-fit and held-out accuracy

For actual local increment-error magnitude E at one fixed IVP state/step/order and a predicted magnitude d, use the log ratio of two methods. The no-fit skill is

\[
1-\frac{\sum w\left(\log(E_i/E_j)-\log(d_i/d_j)\right)^2}
        {\sum w\left(\log(E_i/E_j)\right)^2}.
\]

The baseline predicts equal errors. The statistic can be negative. Only positive finite score ratios enter it; coverage is reported separately, without an arbitrary positive logarithm floor. Pair concordance includes tied predictors as half correct, excludes actual ties at a relative tolerance of 1e-10, and admits meaningful zero predictors. Cases have equal source, then domain, subtype and formulation weights. Method pairs have equal weight per pair of independent construction families; repeated formulae from the same family do not count as independent pair evidence. Within-order/same-step ratios eliminate both absolute unit and step scale. This is descriptive held-out performance, not a claim that actual method families or applications are random samples with known population frequencies.

At the fine step H/2, the all-method score results on the 45 independent cached workloads are:

| Score (no fitted slope or intercept) | p=5 | p=6 | p=7 | p=8 |
|---|---:|---:|---:|---:|
| Relative max, log-ratio skill | .7817 | .4858 | .2927 | −.1435 |
| Relative ℓ₂ | .7891 | .4389 | .4725 | .0408 |
| Conventional ℓ₂ | .7386 | .3049 | .2646 | −.6075 |
| Scalar-signature ℓ₂ | .7405 | .3868 | .2789 | .0879 |
| Full problem-specific principal contraction | .9782 | .9328 | .9597 | .8699 |
| Problem-specific contraction using P e | .8989 | .7992 | .7886 | .3671 |
| Atlas-trained Gram, relative normalization | .7791 | .3084 | .2906 | −.3085 |
| Atlas-trained Gram, conventional normalization | .7908 | .5039 | .4107 | −.1552 |

The principal predictors have positive-score coverage 97.05% at order six (the other entries above have full coverage). Scalar projection is exact before finite-step effects on autonomous scalar and chain-visible IVPs; it is approximate on coupled or time-dependent fields and gives much weaker performance as p grows. On the vector/time-dependent subset at p=8, its log-ratio skill is .3059 compared with the full contraction's .8697.

Pair concordance for relative ℓ₂ is .905, .771, .751, .631; conventional ℓ₂ .877, .697, .751, .406; full principal .982, .985, .979, .963. The comparison reflects heterogeneous formulae with different stability polynomials. The fixed-polynomial tests below remove that source of variation. The modest order-five norm advantage and the poor order-eight conventional ranking survive dropping any single external domain; the latter's score ranges from −.677 to −.529.

The learned Gram descriptors are formed solely on the old atlas. For each training point, normalize its elementary-differential Gram by trace, then average with domain, subtype, model and state weights. This uses no actual target-table error data, and is valid even for entirely new formulae. A stricter crosswalk excludes the corresponding old broad scientific domain(s) for every external test. It does not materially rescue order-eight performance. All source-wise, domain-excluded, stage-budget, published-only and structure-stratified reports are included.

In particular, the p=5 published-only panel (ten literature formulae) has relative ℓ₂ skill .819 and concordance .920. This should **not** be conflated with earlier fixed-polynomial family tests or studies using different aggregation and method panels. With just two literature formulae at p=7 or p=8, no meaningful out-of-family training within the literature-only panel is possible.

## 4. Distinguish descriptor dimension and response geometry

A low-dimensional picture on a given panel can arise in two different ways, neither of which is a guarantee of scalar predictive accuracy.

First, balance the methods by construction family and normalize each signed residual vector to unit Euclidean length in the indicated coordinate normalization. Fit its singular vectors *without using any ODE outcomes*. Across the observed whole panels, the first three components capture:

| Quantity | p=5 | p=6 | p=7 | p=8 |
|---|---:|---:|---:|---:|
| Relative signed shape energy | .970 | .975 | .991 | .984 |
| Conventional signed shape energy | .899 | .846 | .969 | .949 |

But those figures are in-sample. For each comparison, remove **both compared construction families** before computing the singular vectors. Project each held-out method's own exact residual vector onto the first three *available* trained directions, and contract with the new model's actual derivatives. (This uses method coefficients and held-out field information, not held-out error observations.)

| Relative signed reconstruction | p=5 | p=6 | p=7 | p=8 |
|---|---:|---:|---:|---:|
| Mean held-out descriptor energy | .936 | .772 | .596 | .522 |
| Worst held-out descriptor energy | .687 | .089 | .181 | .040 |
| Fine-step actual log-ratio skill | .826 | .646 | .542 | −.316 |

The conventional reconstruction yields actual skill .799, .541, .372, −1.474. At p=7 and p=8 retaining three directions is impossible because only two method families remain; these entries use both available directions. Every budget-specific reconstruction also excludes the compared stage budget, not just the particular methods. Full available-span results, minimum reconstruction energy and training rank/size ranges are retained. High in-panel PCA energy is compatible with a severe family transfer failure, so a handful of singular vectors fit to today's tableaux is not a sound general replacement for the signed residuals.

Second, fit an uncentered second-moment matrix to unit centered **squared principal loss directions** on the 96 prior-atlas states. Project the *known held-out task direction* onto this frozen method-space basis. The average direction energy on independent workloads captured by two components is .906, .981, .997, .853, and by three is .939, .995, 1, 1 respectively. The last two three-component results are trivial because there are only four methods. This is representability of new comparison directions, not prediction without the held-out task geometry or explained variance of an intrinsic scalar score. Actual finite-step direction energies are separately tracked.

## 5. Hold stability polynomial fixed

The existing order-five six-stage parametric realization provides two synthetic controls, each with eight tableaux and one fixed stability polynomial. Compare on the nineteen external structural-gap cached IVPs, excluding the two atlas-alias/collision entries. This reuses the already computed individual one-step errors. Do not interpret these related parameter values as sixteen separately constructed numerical methods.

For both α=1/720 and α=1/1000 (the z^6 coefficient), exact signed rank is 3, affine rank 2, and squared residual-product rank 5 (contrast dimension 4). The four-dimensional centered quadratic structure was derived in the earlier family-space study. The new gap holdout gives:

| Quantity | α=1/720 | α=1/1000 |
|---|---:|---:|
| Relative ℓ₂ log-ratio skill | .6868 | .2253 |
| Conventional ℓ₂ | .7040 | .2094 |
| Relative max | .7097 | .1966 |
| Atlas-trained relative Gram | .7299 | .3913 |
| Scalar-projected principal contraction | .5700 | .6963 |
| Full principal contraction | .9624 | .9967 |
| Known squared direction energy within signed linear span | .8630 | .7466 |
| Worst state signed linear projection energy | .7089 | .2579 |

Thus two signed affine coordinates exactly describe these particular method residual vectors but do not suffice linearly for their squared losses. Unlike the near-linear squared comparison geometry seen for the order-four optimizer panel, a quadratic treatment is substantial here.

There is also a genuinely separate **literature** fixed-polynomial pair: Dormand–Prince 65 (6) and Verner 65 (6), both eight-stage order-six tableaux with identical degree-seven stability polynomial. For the same 45 external IVPs three purely chain-visible problems give tied errors. Relative max is tied (concordance .5); conventional ℓ₂ has concordance .546 and log-ratio skill −.032. The full order-seven principal contraction has concordance .882 but **negative log-ratio skill −.748** (95.67% positive-score coverage). Matching R exposes weakly expressed leading nonlinear residuals; the empirical failure is not necessarily a failure of the B-series error mechanism.

## 6. Signed higher-grade check, without new solves

The previously computed derivative maps include every grade up to nine. For p=5,6,7 we can test the signed finite-step expansion rather than compare magnitudes grade by grade. If \(e_t\) means the residual at that tree's own grade, calculate

\[
\left\|\sum_{n=p+1}^{q} h^n\sum_{|t|=n} e_t\,\mathbf F_t(y)\right\|.
\]

All higher-grade tableau residuals are calculated in rational arithmetic. Terms are summed **as vectors** before taking their norm; this preserves cancellation between grades. Ratios and rankings require no fitted constants. Only grades already available in the derivative maps are used; no degree-ten result at p=8 is claimed.

| Panel | Principal only | Add next grade | Through grade 9 |
|---|---:|---:|---:|
| p=5, all | .97819 | .99261 | .99984 |
| p=6, all | .93276 | .99108 | .99579 |
| p=6, published | .94937 | .99958 | .999996 |
| p=6, fixed-polynomial pair | **−.74753** | **.98631** | **.999983** |
| p=7, all | .95967 | .96332 | .96332 |
| p=7, published | .97516 | .99601 | .99601 |

Values are held-out fine-step pair-log skills; higher-grade p=6 predictions have full positive-score coverage and the fixed-polynomial pair has perfect ranking of all untied comparisons once grade eight is included. The observation supports a concrete explanation of the apparent principal failure: the next exact-order terms can be important when linear order is higher than the full method order, or when the principal contribution is small in a particular field. It supports retaining signed structure rather than relying only on a scalar magnitude. This is a **problem-aware diagnostic**, not a newly selected problem-independent error score.

## Conclusion

The exact scalar quotient by vertex degree profiles is principled and often informative, but high-order vector problems reveal missing information. A handful of empirical signed axes can summarize existing methods while transferring poorly to new method families, especially in the small order-eight panel. Fixed-polynomial comparisons and signed higher-grade contractions give stronger evidence about the underlying mechanism than a pooled PCA explained-variance value. For an intrinsic scorecard, the conventional/relative residual norm and linear-chain descriptor remain cheap summaries; the signed residual representation retains substantially more information when one needs actual model-specific predictions. No single norm is established as universally preferable at orders five through eight.

## Reproduction

Read the previously published benchmark's exact `tables.py` and `published-tableaux.json`; the application atlas's `jet.py`, `local.py`, `matched.py`, `catalog.json`, and `states.json`; prior finite-step `hierarchy.py`; and coverage `multijet.py`, `atlas-grams.npz`, and `principal-atlas.json`. The compact stored `holdout-jets.json.gz` embeds the external model source manifests and actual-error subsets, so replay of the main analysis does not need previous raw caches or reference-flow integrations.

Set the environment paths in `collect.py` to the corresponding existing packet directories (`RK_BENCHMARK`, `RK_ATLAS`, `RK_THEORY`, `RK_COVERAGE`, `RK_FACTOR`, `RK_GAPS`, `RK_SPATIAL`, `RK_EARTH`, `RK_NEW`, `RK_CENSUS`, `RK_ANALYTIC`, `RK_CENSUS_INCREMENT`). `RK_THEORY/finite-step` supplies `hierarchy.py`; if the published paths differ, set the corresponding PYTHONPATH. The workspace defaults are provided for convenience.

With NumPy, gmpy2/MPFR, and the prior modules' dependencies:

```sh
# Read exact methods and compact new-source + reconstructed atlas evidence:
OPENBLAS_NUM_THREADS=1 python profiles.py
OPENBLAS_NUM_THREADS=1 python transfer.py
OPENBLAS_NUM_THREADS=1 python fixed_polynomial.py
OPENBLAS_NUM_THREADS=1 python higher_grade.py

# Optional full derivative-map regeneration on existing states, not new RK solves:
OPENBLAS_NUM_THREADS=1 python collect.py --workers 3
OPENBLAS_NUM_THREADS=1 python train_missing.py --workers 3
```

The fixed-polynomial analysis uses the earlier `matched-local.json.gz` gap cache. Collecting the complete evidence again requires the prior raw Earth/spatial/gap one-step error caches, not needed for the analysis replay. The compact receipts avoid copying whole numerical trajectory caches. This is numerical and exact-rational analysis, not a new Lean theorem or a stage-count result.
