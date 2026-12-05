# Independent-source accuracy holdout for four-stage, fourth-order ERK

The question is whether the principal rooted-tree defects of four-stage, fourth-order tableaux give a small practically informative representation of accuracy. This packet tests a frozen family of eight previously studied methods plus six exact rational near-optima on a wholly new source tranche. All tables have the same stability polynomial. The experiments do not include selected parameter variants as independent systems and do not use the new observations to select a score or a tableau.

## 1. Application structure, not sample multiplication

The catalogue was fixed before observing any errors. Each entry has a primary source for its governing mechanism, a distinction from related earlier models, the complete numerical right-hand side, the illustrative initial data, mesh, parameters, and branch restrictions. The examples are nondimensionalized mathematical IVPs, not claimed reproductions of empirical calibrations.

| Broad domain | New formulation | Structural distinction |
|---|---|---|
| Computational mathematics | [Overdetermined Gauss–Newton flow](https://doi.org/10.1007/s10013-020-00441-z) | Rectangular residuals, inverse normal metric |
| Computational mathematics | [Primal–dual constraint flow](https://www.sciencedirect.com/science/article/pii/S1751570X25001001) | Coupling to an evolving dual multiplier; nonlinear illustrative equality, no convex convergence assertion |
| Computational mathematics | [Logarithmic-mean graph transport](https://arxiv.org/abs/1102.5238) | Nonlocal nonlinear transport metric of a quadratic energy |
| Computational mathematics | [Continuous QR evolution](https://doi.org/10.1137/S0036142993247311) | Orthogonal-frame dynamics and logarithmic triangular growth |
| Mechanics/materials | [Bouc–Wen](https://doi.org/10.1061/JMCEA3.0002106) | Smooth positive-loading branch of a hysteretic restoring law |
| Mechanics/materials | [Giesekus tensor shear](https://doi.org/10.1016/0377-0257(82)85016-7) | Quadratic tensor mobility; separate constitutive equation from FENE-P |
| Continuum | [Homogeneous k–epsilon closure](https://doi.org/10.1016/0045-7825(74)90029-2) | Positive kinetic/turbulent-dissipation two-scale feedback |
| Continuum | [Shallow-water pressure flux](https://publications.imp.fu-berlin.de/478/) | Coupled conservative nonlinear depth and momentum flux |
| Continuum | [Cattaneo heat-flux relaxation](https://www.sciencedirect.com/science/article/pii/S0735193307001637) | Independent flux memory rather than algebraic Fourier flux |
| Cosmology | [Scalar-field FLRW expansion](https://doi.org/10.1103/PhysRevD.57.4686) | Self-consistent Friedmann rate and scalar/fluid evolution |
| Economics | [Isoelastic Cournot adjustment](https://www.sciencedirect.com/science/article/abs/pii/S0096300313000192) | Marginal feedback through the reciprocal of aggregate output |
| Networks | [Normalized nonlinear alignment](https://doi.org/10.1137/120901866) | State-dependent row normalization of pair interactions |

The new catalogue contains twelve mechanisms and no mesh, coordinate, IC or parameter repetitions. The previously published structural census admits ten of these as new exact support templates (five rational, three polynomial, two analytic). Each passes the old symbolic grammar, exact coordinate rescaling and relabeling replay, and comparison against the entire previous classified inventory. None of their fingerprints coincide. The conservative count under the existing grammar therefore rises from 234 to **244**. Logarithmic transport and the square-root constraint in FLRW remain outside that grammar and receive no additional certified-template credit. Different fingerprints are not a theorem of inequivalence under arbitrary nonlinear coordinate changes or an assertion of twelve statistically independent application domains.

The smooth-branch constraints, conservation-compatible mass initialization, and orthogonal-frame initialization are retained. In QR the numerical stages are not artificially projected to the manifold.

## 2. Exact arithmetic and signed defect geometry

For each order-five rooted tree \(t\), write the conventional B-series residual and relative residual as

\[
e_t=\frac{\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)},\qquad
r_t=t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1.
\]

Every test uses a true classical-order-four explicit four-stage tableau. Classical RK4, 3/8, the six certified conventional/relative norm optima (lexicographic, ℓ₁, ℓ₂), and the six short rational near-optima constitute the fourteen-method panel. Exact rational order conditions and the rounding of the algebraic optima at all tested formats are replayed before computing the errors.

Use the signed coordinates established in the prior family study:

\[
U=(5c_2-2)/2,\qquad V=(5c_3-3)/3,\qquad
W=-(12UV+2U-3V+2)/15,\qquad
Q=20\mathbf b^T\!(A\mathbf c)^{\odot2}-1.
\]

The order-five residuals in the elementary-weight order

\[
 A^3\mathbf c, C A^2\mathbf c, A^2\mathbf c^{\odot2}, C A\mathbf c^{\odot2},\ A C A\mathbf c,\ C^2A\mathbf c, A\mathbf c^{\odot3},\ \mathbf c^{\odot4},\ (A\mathbf c)^{\odot2}
\]

(with \(\mathbf b^T\) applied) are exactly \((-1,1/4,U,-U/4,V,-V/4,W,-W/4,Q)\). Every identity is tested in rational arithmetic for all fourteen tables. Thus the principal local truncation error vector is affine in four signed coordinates, even though the family itself is described by two clocks. In any fixed smooth ODE at a point, its coefficient vector is obtained by contracting those residuals with the corresponding elementary differentials.

Here two points of each reference flow (initial and at \(2H\)) and three step lengths \(H,H/2,H/4\) give 1,008 one-step errors. Independent Taylor methods (176 and 238 bits) produce the flow reference and DOP853 checks its binary64 value. Method evaluation at 352 and 256 bits agrees to better than \(2^{-238}\) in normalized absolute increment. Maximum Taylor reference disagreement is \(1.384\times10^{-36}\), maximum DOP853 norm difference \(1.813\times10^{-16}\); no reference-floor errors. Mixed directional elementary differentials reproduce the independently computed fifth Taylor coefficient to relative norm disagreement at most \(4.05\times10^{-15}\). The minimum principal cancellation ratio is .057, so none of the 336 state/method principal magnitudes requires interpreting a near-zero double-precision cancellation as exact.

**Geometry is not a universal scalar prediction.** At each state let \(P_i\) be the principal coefficient magnitude of method \(i\), and let the normalized comparison direction be the centered vector of \(P_i^2\) divided by its Euclidean norm. Project this *known problem-dependent direction* onto method-space spans of the two clocks or the four signed residuals. Equal weight is given to broad domains, then subtypes, formulations and the two states. Rankings count tied predictors as half and omit tied actual errors. The rational methods are closely related members of the same family, not new independent method pedigrees.

| Panel and subspace | Principal-direction energy captured | Worst state | Concordance with actual fine-step errors |
|---|---:|---:|---:|
| Eight, two clocks | .916391 | .336964 | .887153 |
| Eight, four signed residuals | .999630 | .993123 | .991071 |
| Eight, full principal contraction | 1 | 1 | .995536 |
| Fourteen, two clocks | .904862 | .213867 | .894612 |
| Fourteen, four signed residuals | **.999518** | **.991932** | **.994963** |
| Fourteen, full principal contraction | 1 | 1 | .995650 |

For the fourteen-table panel, the corresponding signed projection captures .999517 of the *actual* fine-step squared-loss comparison energy; equal-model instead of equal-domain weighting gives .999187 for principal directions. Removing any one broad domain leaves the average signed principal energy between .999422 and .999842. The two-clock average ranges .888142–.940398, and the worst two-clock insufficiency is substantial.

A truly independent PCA fit on the earlier 48-formulation, eight-table panel (94 informative states) captures .626723, .955945, .994893 and .999570 on the new eight-table held-out directions with one, two, three and four components respectively. PCA uses a fitted prior distribution of comparison shapes; the four signed coordinates have no fitted parameters. The full squared-loss comparison can require quadratic terms in the four variables. On fourteen methods the signed and pair-product span has rank thirteen, the entire centered panel dimension, so its 100% energy is not evidence of a useful low-rank empirical approximation.

### A necessary qualification: least squares projection is not linearization

The affine principal vector representation gives an exact polarization identity. With \(\mathbf v_i\) the principal local error coefficient vector, \(\bar{\mathbf v}\) its panel mean, and \(\mathbf d_i=\mathbf v_i-\bar{\mathbf v}\),

\[
\|\mathbf v_i\|^2-\operatorname{mean}_j\|\mathbf v_j\|^2
=2\langle \bar{\mathbf v},\mathbf d_i\rangle+
\|\mathbf d_i\|^2-\operatorname{mean}_j\|\mathbf d_j\|^2.
\]

The first term belongs to the signed linear span and can be calculated directly, without fitting the realized comparison directions. Keeping only that term yields .705796 average domain-balanced direction \(R^2\), .541858 equal-model, and **−2.612797 in the worst state**, although it still gives .967949 fine-step pair concordance. The high best-projection energy does not warrant discarding the quadratic term. The affine vector representation is exact; the near-linear fit to squared error is empirical and depends on this method panel.

## 3. Scalar errors are not sufficient predictors

The fixed scalar norm of the principal residuals, by contrast, is only a modest predictor of measured local error. The baseline for a no-fit log-ratio \(R^2\) is equality of every method pair; the prediction is the log ratio of the two intrinsic residual norms. Error magnitudes and not their squares are used for this comparison.

| Intrinsic score (fourteen methods) | Fine-step pair concordance | No-fit pair-log \(R^2\) |
|---|---:|---:|
| Relative ℓ₁ | .5200 | −.0330 |
| Relative ℓ₂ | .5470 | .0634 |
| Conventional ℓ₁ | .5224 | −.2888 |
| Conventional ℓ₂ | .5498 | .1292 |
| ℓ∞ (either normalization, constant across this panel) | .5000 | 0 |
| Problem-specific full principal magnitude | .9957 | .999571 |

The last line is a task-specific oracle, not an eligible intrinsic single score. The conventional ℓ₂ norm remains a simple defensible magnitude, but this independent panel does not show strong predictive power for a scalar. Individual domains can reverse the relative/conventional rankings. No estimated universal ODE sampling frequency or statistical significance across independently sampled numerical methods is claimed.

All six short-rational near-optima preserve the exact fourth-order equations. On these new flows their domain-balanced geometric error ratios against their corresponding algebraic targets lie between .9964 and 1.0059, and the worst individual state/mesh ratios over all six targets lie between .9728 and 1.0451. The practical distinction is small here even under rigorous optimization of the target norm.

## 4. Arithmetic validation on independently seeded states

The arithmetic experiment uses 128 independently seeded starts per formulation, split equally into two replicas. Perturbed starting values are evolved to an independently chosen short flow time, preserving important initial constraints (graph total mass and QR orthogonality). Across 1,536 draws, fourteen exact tables, three MPFR significand precisions (11,24,53), and two meshes (\(H\) and \(9H/80\)), there are 129,024 complete paired method/condition cases, and no failures. Initial value, time, and step are rounded identically for all tableaux. Compact aggregate rows retain RMS, 95th percentile, bias norm, centered RMS, exact-zero fraction and independent-half RMS. The check against 352-bit references at the first draw for every model/mesh/precision differs by at most \(4.021\times10^{-61}\) in normalized error. This is the same direct Butcher accumulation convention as before.

Coefficient error compares the exact and format-rounded tableaux at high precision, while arithmetic error compares finite-precision evaluation with the same rounded tableau. The increment errors are normalized by \(u|h|\|f(y)\|_{\rm RMS}\); stored-state errors use \(u\) times the reference output-state RMS. No aggregate here conflates true-flow truncation with arithmetic.

* Coefficient-leakage rank agreement between independent halves: 1.000. Domain-balanced median pair ratio: 43.76. The previously frozen leading nonzero tree-residual grade, followed by its symmetry-normalized maximum magnitude, has pair concordance .8718 (all fourteen) or .9048 (original eight). Same-grade pair log-ratio \(R^2\) is .998950 on 46.89% coverage, .998671 on 41.67% coverage for the original eight.
* Three-eighths continues to have the smallest coefficient-only error in all three precisions. The overall geometric normalized coefficient error is \(1.083\times10^{-6}\), versus .49778 for classical RK4. Earlier exact quantization analysis established that its first two grades vanish identically in binary precision at least four; every dyadic tableau necessarily fails some third-order equation.
* Arithmetic-only pair agreements are much weaker: independent-half agreement .53645 and median ratio 1.04236. The median stored-state finite-error ratio is only 1.00017. The largest difference is not generally caused by the choice between these well-conditioned same-stage tableaux.
* Coefficient error is predominantly systematic: median signed mean magnitude / RMS .99558, versus .09986 for full arithmetic and .08929 for ideal-oracle RHS arithmetic. Their normalized cross-inner-product median is −.00623.
* Pure arithmetic scores give approximately chance-to-.57 concordance. None justifies naming a robust arithmetic winner.

The result supports maintaining separate intrinsic principal-defect and format-specific lower-grade coefficient-leakage descriptors. A problem-dependent contraction of the signed defects is powerful when a specific model is available, but replacing those defects by a universal scalar discards information that matters.

## Replay and outputs

This packet reuses the following separately published kernels, not copied reference trajectories:

* `RK_WORKSPACE`: local workspace containing the preceding lanes, if present.
* `RK_ATLAS`: application-atlas packet with `jet.py` and `local.py`.
* `RK_COVERAGE`: mixed directional derivative kernel `multijet.py`.
* `RK_ROUNDOFF`: earlier RK4 optimizer arithmetic packet with `tableaux.py`, `simulate.py`, `analyze.py`, `leakage.json.gz` and `analysis.json`.
* `RK_OPTIMA`: certified eight-table `tables.json`; prior-atlas `local-results.json.gz` is alongside it.
* `RK_DISTRIBUTION`: prior distribution module and its own dependencies.

Use Python with NumPy, SciPy, gmpy2/MPFR and SymPy. With the dependencies set as above:

```sh
python catalog.py
OPENBLAS_NUM_THREADS=1 python exact.py --workers 3
OPENBLAS_NUM_THREADS=1 python arithmetic.py --jobs 2 --draws 128
OPENBLAS_NUM_THREADS=1 python analyze_new.py --output /tmp/summary.json
python structural_audit.py --census-dir "$PREVIOUS_CENSUS" \
  --analytic-dir "$ANALYTIC_CENSUS" --increment "$PREVIOUS_INCREMENT"
```

The compressed observations and summary retain all comparisons and domain-weighting sensitivity without raw state caches. The summary is the JSON produced by the analysis, compressed with gzip -n. The structural audit uses the earlier census and its existing symbolic functions, not any new fingerprint criterion. The original order-four proofs and previous family-space proofs remain separate; this is a numerical experiment and symbolic census replay, not a new Lean theorem or general RK order bound.
