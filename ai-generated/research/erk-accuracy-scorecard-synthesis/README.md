# A consolidated explicit Runge–Kutta accuracy scorecard

**Recommendation.** Alongside order and stage count, keep the four agreed absolute-stability measures: connected negative-real-axis and imaginary-axis reaches, largest contained origin-centered left half-disk radius, and largest contained disk tangent to the imaginary axis at the origin. For accuracy, add one generic smooth truncation magnitude, a separate linear truncation descriptor, a precision-indexed coefficient leakage descriptor and, if a standard implementation is fixed, one arithmetic conditioning measure. Retain the signed rooted-tree coefficient vector as the underlying mathematical data. Do not combine these items into a weighted accuracy index: they describe different effects, in different asymptotic regimes. This synthesis uses completed experiments and exact identities only; it adds no ODE solves, independent method families, or stage-count results.

## 1. Recommended definitions

Fix a real ERK tableau of exact classical order \(p\). For a rooted tree \(t\), let \(t!\) be its tree factorial and \(\sigma(t)\) its symmetry factor. The **signed relative** and **conventional B-series** residuals are

\[
r_t\coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1,
\qquad
e_t\coloneqq \frac{r_t}{t!\sigma(t)}.
\tag{1}
\]

In exact arithmetic the leading one-step state error is \(h^{p+1}\sum_{|t|=p+1}e_t F_t\), where \(F_t\) is the elementary differential of the ODE at the starting point. Store the signed vectors, not just their absolute magnitudes.

The default generic truncation scalar is the maximum relative principal order-condition discrepancy. The standard symmetry-normalized B-series principal coefficient norm answers a different calibration question:

\[
D_\infty\coloneqq\max_{|t|=p+1}|r_t|,
\qquad
D_{\rm B}\coloneqq\left(\sum_{|t|=p+1}e_t^2\right)^{1/2}.
\tag{2}
\]

The former is exactly the worst relative error on individual tree-isolating polynomial calibrations. The latter is the sharp principal-error envelope when the elementary-differential column matrix has Frobenius norm at most one. Keep the conventional coefficient norm available as a standard alternative or an additional reporting column, not an independent error mechanism.

For linear autonomous problems report the linear order \(\ell\) and the first nonzero relative chain discrepancy:

\[
\ell\coloneqq\max\{j:R(z)-e^z=O(z^{j+1})\},\qquad
D_{\rm lin}\coloneqq
\left|(\ell+1)!\,\mathbf b^T\! A^{\ell}\mathbf1-1\right|.
\tag{3}
\]

The whole stability polynomial determines these. Larger \(\ell\) is an asymptotic order improvement, not a claim of uniformly smaller finite-step error.

Coefficient conversion is a different mathematical perturbation. At specified binary significand precision \(q\), round the actual coefficients once to \((\widehat A,\widehat{\mathbf b})\) and set the unit roundoff to \(u=2^{-q}\). Report the first grade \(k\) with nonzero \(d_t(q)\) and its maximum magnitude:

\[
d_t(q)\coloneqq\frac{\widehat{\mathbf b}^T\!\boldsymbol\Phi_t(\widehat A)
-\mathbf b^T\!\boldsymbol\Phi_t(A)}{u\sigma(t)},
\qquad
k\coloneqq\min\{|t|:d_t(q)\ne0\},\qquad
D_q\coloneqq\max_{|t|=k}|d_t(q)|.
\tag{4}
\]

Use \(k=\infty\) and magnitude zero if the maps agree identically. This is an exact format-specific descriptor of the changed RK map, not noise from evaluating a step.

The relative Euclidean norm \(\|\mathbf r\|_2\) is an equally meaningful alternative: it gives the sharp envelope under unit Frobenius norm of the matrix whose columns are \(F_t/(t!\sigma(t))\). On current evidence there is no compelling reason to report all three norms as separate quality directions. In particular, do not conflate conventional versus relative *normalization* with the choice of 1-, 2-, or infinity norm.

For the arithmetic measure, use separate multiply and add operations in direct Butcher form, ordered as stored, skipping zeros; assume normal binary arithmetic with an unrestricted exponent range and no fused operations. Let \(j_1<\cdots<j_m\) index the nonzero stored weights. The model for the small-step scalar linear test with one rounding of each returned slope gives

\[
\begin{aligned}
C_{\rm out}^2&\coloneqq
 \sum_{b_i\notin\{0,\pm 2^a:a\in\mathbb Z\}}b_i^2+
 \sum_{i=2}^{m}\left(\sum_{v=1}^{i}b_{j_v}\right)^2,\\
C_{\rm stage}^2&\coloneqq\sum_{i:A_{i,:}\ne0}b_i^2,\\
C_{\rm store}^2&\coloneqq\|\mathbf b\|_2^2,\\
K_0&\coloneqq\sqrt{C_{\rm out}^2+C_{\rm stage}^2+C_{\rm store}^2}.
\end{aligned}
\tag{5}
\]

Here use the format-rounded coefficients when predicting that format. Exactly repeated computational stages/operations must be recognized if modeling their errors coherently. Formula (5) is a reference-test quantity, not a general theorem about RNE. In the small-step model for a smooth actual ODE the stage term instead multiplies the mean of \(\|D_y f\,\operatorname{diag}(y)\|_F^2/\|f\|_2^2\); nonautonomous clock rounding and nondyadic step multiplication contribute further terms. Under the independent relative binade phase approximation, the normalized RNE increment RMS is approximately the resulting square root divided by \(\sqrt6\). In a general finite-step calculation, propagation and intermediate row magnitudes matter as well. This is why (5) is a conditional score, and its three components should be kept available.

## 2. What the experiments actually support

Use the weighted log ratio of two same-order methods' positive errors on the same ODE, state, step, precision and channel. The no-fit prediction from a scalar is the log ratio of its scores. In the table below, skill is one minus squared log-ratio prediction error divided by the squared observed log ratio (baseline: equal method errors). This is **not** PCA variance, prediction of raw errors across different ODE units, or explained population variance. Ranking concordance is a separate statistic. We balance source, domain, subtype, equation structure and method-construction pedigree; repeated states and formats do not get new independent votes.

### Smooth exact-arithmetic truncation

Ten published p5 formulas from nine construction families on 74 application formulations:

| Normalization | \(\ell_1\) skill | \(\ell_2\) skill | \(\ell_\infty\) skill | \(\ell_2/\ell_\infty\) rank concordance |
|---|---:|---:|---:|---:|
| Conventional | .718 | .777 | .788 | .885/.898 |
| Relative | .766 | **.809** | .806 | .898/**.909** |

Relative normalization helped this panel, but not every field. The difference between relative 2- and infinity norms is small. On the 48-formulation atlas and all 26 p5–8 tableaux, between-family ranking concordance for relative max was .928/.848/.871/.749 versus conventional \(\ell_2\) .878/.774/.834/.333. This and the simple worst-tree interpretation favor relative max as the primary relative number. The p7/p8 published samples each have only two independent families, so those apparent differences are not definitive.

The decisive counterweight is the *matched-polynomial* evidence. At p5 and fixed \(R(z)=P_5(z)+\alpha z^6\), different six-stage members of the same exact-order family had typical local error ratios (largest/smallest) of 17.0 and 8.9 at \(\alpha=1/720,1/1000\) on the 18-mechanism gap set. Separately, bounded convex mixtures of unrelated published parents at fixed \(R\) had median largest/smallest ratios 5.56 and 3.03. The mixtures span a five-dimensional affine principal-residual space, but generic scalar rankings among disjoint parent pedigrees were only .638/.551 (relative max) and .546/.570 (conventional \(\ell_2\)). On the fixed-\(R\) fourteen-table p4 holdout, conventional/relative \(\ell_2\) yielded log skills .129/.063, whereas contracting the actual signed principal error with the problem derivatives gave .999571. Thus a good pooled score need not solve the interesting same-stability-polynomial problem.

### Precision-indexed coefficient conversion

Among the 26 p5–8 rational tables over significand precisions 4–113, the rounded-tableau first failed grade is one in 2,549 cases and two in 311. In general a finite binary tableau cannot retain every third-order condition: its third chain weight is dyadic, not \(1/6\).

On 45 independent external application formulations, the literature-only first-grade-then-size rule has comparison concordances .878/.982/1/1 by orders five through eight. On **same-leading-grade positive-score** pairs, the no-fit log skills are .910/.918/.947/.965, with coverage .689/.741/1/.667. Comparing different leading grades' sizes without step/derivative scales would be unjustified. The signed low-grade contraction through grade five attained skill exceeding .99997 in every full panel. This last result uses the problem's derivatives, not just the tableau.

Rounding phases of rational coefficients are eventual periodic functions of \(q\). For example, Higham–Hall 5 retains exact consistency at every binary precision \(q\ge6\), even though its coefficients are not all dyadic; an independent-coefficient phase model gives a positive consistency variance. Exact modular cross moments substantially improve expected-phase results on some panels. They are useful diagnostics of rational coefficient storage, but a uniform distribution of precision phases is not the actual choice of arithmetic format. At a known \(q\) use the exact deterministic descriptor.

### Arithmetic after rounding the coefficients

The separate independent state ensembles cover 28 discovery and 13 gap-holdout formulations. They measure RMS error in the increment, relative to the exact rounded-tableau increment at the same state. These are not realized single-step error magnitudes. Among published tables:

| Ideal once-rounded RHS, no-fit log-ratio skill | p5 | p6 | p7 | p8 |
|---|---:|---:|---:|---:|
| Static \(K_0\), discovery | .807 | .819 | .551 | .644 |
| Static \(K_0\), independent holdout | .866 | .875 | .631 | .805 |
| Context energy, independent holdout | .964 | .945 | .641 | .797 |

The context model's median actual/predicted normalized RMS on holdout was 1.05–1.06 and its 90th percentile 1.14–1.16. But for nonnegative-weight p5/p6 tables its holdout skills fell to .422/.374. With full RHS internal arithmetic results were weaker; final stored-state RMS method ratios were near 1.001 with unstable fine rankings. The coefficient leakage scalar gave enormously **negative** arithmetic-channel log skill: these are demonstrably different effects. Do not infer an arithmetic winner for two ordinary near-tied methods.

### How many independent directions?

Earlier three-block PCA on within-order local error profiles explained 80.5% of rank variation and 89.7% of standardized log variation with three components. Rank-three held-family/source matrix completion skill was .717/.835, using other-domain measurements of the held-out methods. The named scores do not thereby explain those fractions of variation on previously unseen solvers and ODEs. Exact principal signed ranks in the 26-method panel are 10/6/4/4 at p5–8 (tree-space dimensions 20/48/115/286); the limited sample strongly constrains higher-order inference. Four signed coordinates suffice for the principal vector of four-stage p4 tableaux, but that special family result does not imply four universal scalar accuracy axes.

## 3. What not to make into defaults

The following are useful only for a specified objective or as stress diagnostics (they should not supplant the primary entries):

- A norm of the entire linear remainder on an arbitrary reference disk/circle, Gaussian or interval. The full polynomial and linear order are more transparent; among 91 distinct-polynomial between-family pairs the tested unit-circle norm changed no strict principal-chain ranking. There can still be genuine finite-step ranking reversals.
- Extra unsigned truncation norms for every branch class or a random-recursive-tree RMS as a universal accuracy improvement. The latter has a canonical increasing-labeling distribution and can improve p6, but performed worse on other orders and several fixed-\(R\) controls. Signed cancellation is more important than trying many weights.
- Empirical low-rank coordinates or learned combinations of all six scores as universal invariants. Small panels and same-family variants exaggerate apparent dimension reduction; cold-start and family-held-out tests do not support additional fitted scalar columns. Signed higher-grade and propagated error maps are powerful *problem-specific* diagnostics, not default scores.
- Absolute output-weight sum, maximum tableau coefficient, and row norms are inexpensive **cancellation warnings**. They are not calibrated error estimates. The finite-step arithmetic transfer polynomial/absolute path bound is useful when internal coefficients are huge or stage scale is not small; it requires a step/test-region or problem-scale convention.
- Stage-storage count, SSP coefficient, internal amplification and invariant-preservation order answer separate practical, stability or geometry questions. They need not track general smooth exact-flow accuracy. For unresolved continuous slope changes there is an exact worst event-phase ramp error (the Peano-kernel maximum); for time-dependent forcing there are weak-stage-order response functions. Report these when the application warrants, not as universal smooth-error measures.

## 4. Exact and practical obstructions to one universal score

1. **Signed linear algebra.** Two exactly constructed p4 tableaux, with the same 85-stage block matrix and Taylor-\(P_5\) stability polynomial, have relative principal residuals \((1,1)\) and \((1,-1)\) on two branched trees, zero elsewhere. Every absolute principal norm agrees. An actual triangular polynomial ODE has exactly zero error for one and nonzero error for the other; a second ODE reverses this. Arbitrary principal Gram matrices can be realized by such calibrations. Thus neither a fixed unsigned norm nor an ensemble of unsigned norms is a universal ranking.
2. **Linear vs nonlinear and finite step.** Constant autonomous affine equations see only the chain; variable-coefficient affine equations and nonlinear equations can see many trees. A pair with identical grade-three residuals can first differ at grade four. Higher linear order does not guarantee smaller error at every stable step. Even on exact-period quadrature the global error can cancel identically while local errors do not: actual propagated signed vectors, rather than their magnitudes, determine the principal final error.
3. **Arithmetic order and escaping coefficients.** Duplicate slopes with weights \((M,-M,1)\) versus \((M,1,-M)\), \(M\) a large power of two, give the same mathematical Euler update and the same norm of weights. The first can cancel exactly; the second loses the small addend. Separately, the exact p4 four-stage forced-diffusion family with \(c_2=t\to0\) has fixed output weights, diverging internal coefficients and arbitrarily small exact error on the quadratic boundary test. At 53 bits, reducing \(t\) from \(2^{-13}\) to \(2^{-40}\) improved exact truncation by \(2^{27}\) but made actual error about 1,400 times worse. Even the small-step weight energy (5) cannot detect this internal escape. It is essential to distinguish asymptotic calibration from finite-stage conditioning.
4. **Principal vs genuinely different objectives.** In time-varying Dirichlet diffusion, two p5 shapes sharing the entire stability polynomial have orders five/six on a fixed spatial grid but only 9/4 in RMS and two in maximum norm under coupled parabolic refinement. Classical RK4 and 3/8 have identical stability polynomials but their worst unresolved continuous ramp errors are 1/24 and 1/72. A small local quadratic invariant defect can cancel over a period, reversing the final-drift comparison. These phenomena warrant specialized diagnostics, not attempts to pick an all-purpose weighting of tree residuals.

## 5. What is still missing from the numerical coverage?

The last cumulative structural audit plus p4 independent-source holdout yields **244 conservatively distinguished coordinate/support signatures**, not 244 independently sampled scientific mechanisms. The earlier ledger had 315 equation formulations (197, or 62.5%, from a single chaos catalogue), 297 after declared merges, 234 coarse or 239 refined fingerprints, and 45 unresolved. The subsequent twelve new source-traced p4 formulations supplied ten additional conservative signatures. Some later geometric/event/stiffness tests overlap these or use calibration equations and are not added to that count. It is a mixed-protocol inventory: not every case was tested with the same methods, precision, horizons or observables.

**Prioritize the following actual gaps rather than increasing the count of nominal ODEs.**

1. **Independent method families are the dominant information bottleneck.** The primary p5–8 test has 12/6/4/4 tables, of which 10/4/2/2 are published formula entries. Extrapolations and same-pedigree synthetic mixtures are controls, not independent evidence of generalization. Obtain more genuinely distinct practical families, especially p6–8 and orders above eight, with independently prescribed/nontrivial residual directions at fixed stability polynomial. Reuse existing ODE reference and jet caches first.
2. **Comparable, genuinely held-out application trajectories.** The large corpus mostly measures local asymptotics; the unified signed transfer has 48 prior + 45 external full local cases and twelve additional external principal-only cases. Of the 93 full local cases only 14 explicitly depend on time in the exercised formulas, and none has more than 20 state components. The common high-order finite-trajectory experiment has only 11 distinct RHS families; the global principal-error operator was validated on seven polynomial families. Expand long, multiscale and nonnormal dissipative trajectories, long-time Hamiltonian phase/invariant and chaotic *observable/statistical* errors rather than pointwise differences after decorrelation. Current geometric and boundary studies establish mechanisms but are not a broad global benchmark. Use fixed time and work/tolerance as additional observables. This is distinct from adding an initial condition or mesh to the structural census.
3. **Nonautonomous, variable-coefficient and nonsmooth numerics.** The atlas, spatial/Earth, and gap holdouts include explicit-time forcing, variable-affine cases, thermal, mechanical and transport systems, and the dedicated weak-stage-order and continuous-kink studies. However smooth branch tests with guarded events are not tests of event localization, state resets, discontinuous RHSs, grazing or sliding. Cover public benign physical examples of those mechanisms independently; assess event-time and solution error separately, outside the assumptions of ordinary smooth B-series. Time-dependent boundary/forcing at higher dimension and noncommuting linear propagators need independent global examples, not only the precise manufactured heat response.
4. **Actual solver and hardware conventions.** Most evidence is fixed-step direct Butcher MPFR with unbounded exponent range, separate operations, no FSAL reuse or adaptive rejection. Real IEEE binary16/32/64 exponent limits, subnormals, fused operations, low-storage/compensated or mixed-precision implementations, embedded-pair estimators/acceptance logic, and many-step RNE correlations are unsampled or not broadly validated. Distinguish mathematically equivalent implementations and compare errors per RHS evaluation at fixed computational budget; coefficient storage convention must remain controlled. The current increment energy cannot stand in for all of these.
5. **Broader application sampling with a frozen design.** Hundreds of low-dimensional chaos equations are not a probability sample of numerical work. Medium/large sparse semidiscretizations, changing spatial operators, singularly perturbed and differential-algebraic-limit problems (reduce to legitimate ODEs or label separately), actual optimization/variational flows and independent conservation/stiff-source regimes merit more balanced within-field coverage. New application labels alone do not imply a new error direction. Preserve exact source and equation lineage, validate signature collisions and distinct flow regimes, and measure both principal error-form novelty and actual workload differences. Do not treat DAEs or stochastic equations as ordinary RK IVP accuracy tests.

**Specific candidate additions, after source and deduplication review:** the existing census includes smooth Allen–Cahn, Cahn–Hilliard, NLS, Gray–Scott, sine–Gordon, KdV, Burgers, shallow-water pressure and thermal-flux discretizations. It has no comparably broad validated panel of nonlocal nonlinear diffusion (e.g. a fractional porous-medium law), coupled thermoelastic wave/diffusion systems, or deterministic kinetic velocity/space transport with distribution-valued state. These are materially different mathematical mechanisms from changing the mesh of Burgers or the initial data of a chaotic oscillator. For hybrid numerics the existing guarded friction, ice and wetting-front mechanisms and continuous-ramp study should be followed by actual benign valve/relay hysteresis and inelastic contact resets, with independently located event times. A conservative finite-volume flow with an active limiter is a new **numerical regime**, not a new physical equation count when it discretizes the same conservation law. The existing continuous-Newton, low-rank, entropy, QR and constrained dynamics cases should be complemented by near-rank-loss and active-constraint transition tests, counting these as regimes where they share the underlying flow. These are priorities for filling documented gaps, not claims that any candidate has already been sourced, run or certified as a new signature.

Adding good independent methods on the existing broad local panel, a modest independently sourced global-suite extension, and a direct hardware/solver comparison is likely more informative than hundreds of additional nearby ODE states. Freeze the candidate definitions before testing, withhold whole construction and application-source families, separate all error channels and exact-zero cases, and report uncertainty/sensitivity by family rather than by raw trial count.

## Evidence index

The conclusions draw on the exact and numerical receipts of the *structural validation*, *Earth/spatial holdouts and magnitude/norm comparison*, *intrinsic norms*, *same-polynomial pedigree mixtures*, *application atlas and independent gap holdout*, *signed p4 holdout*, *higher signed transfer*, *two-grade transfer*, *rational phase and RNE calibration*, *linear remainder and branch geometry*, *global principal error*, *quadratic invariants*, *event kernel*, *Dirichlet order reduction*, and *structural/analytic census* studies. These are distinct protocols with overlapping equation/method inventories; do not pool their counts as independent trials. This note is a synthesis, not an additional numerical or Lean verification.
