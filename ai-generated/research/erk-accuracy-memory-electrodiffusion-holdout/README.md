# Independent high-order RK accuracy holdout: memory, hysteresis, moving meshes and nonlocal transport

**Result.** Five new equation formulations and a substantially broader high-order method panel reinforce the existing accuracy scorecard. A relative principal norm is a useful coarse descriptor for many order-five to order-eight formulas, but does not reliably measure all finite-step errors. The signed first **two** error grades predict local truncation far better, especially when a fast, nearly linear mechanism exposes a superconvergent stability polynomial. Coefficient conversion and arithmetic remain different effects. Even the arithmetic expression used for the same right-hand side changes between-method roundoff rankings.

This packet uses 52 exact previously verified RK output tableaux through order twelve. It adds five application formulations, not new published method provenance, a new universal scalar, stage-count bounds, or a Lean formalization.

## 1. Independent mechanisms and method coverage

All coefficients, equations, rational starting vectors, branch guards and step sizes are frozen in `catalog.json`. Parameters are dimensionless illustrative choices, not fitted physical parameters. The source papers define the mathematical mechanism; our small spatial discretizations are explicitly stated rather than claimed to be the paper's numerical scheme.

| Mechanism | Dimension | Mathematical distinction and source |
|---|---:|---|
| Exponential-memory generalized Langevin drift | 5 | [Ottobre and Pavliotis](https://doi.org/10.1088/0951-7715/24/5/013). Deterministic drift of an auxiliary-variable representation with nonlinear double-well potential and three relaxation times; distinct from viscous damping, thermostat feedback and tensor constitutive flow. The random forcing is omitted; the result is **not** the stochastic equation's mean solution. |
| Smooth Bouc–Wen loading branch | 3 | [Wen (1976)](https://doi.org/10.1061/JMCEA3.0002106), [Song and Der Kiureghian](https://doi.org/10.1061/(ASCE)0733-9399(2006)132:6(610)). Hysteretic displacement is an evolving internal force in an oscillator. Only the smooth positive velocity/displacement branch is tested; no event or full hysteresis reversal claim. |
| Moving mesh equidistribution | 5 | [Huang and Russell](https://doi.org/10.1137/0731038). MMPDE5 relaxation of mesh coordinates with a positive moving monitor and fixed endpoints. It is not diffusion of a physical scalar; monotone mesh order matters. |
| Periodic ionic electrodiffusion | 12 | [Liu and Wang](https://www.sciencedirect.com/science/article/pii/S0021999114001624), [periodic PNP discretization](https://www.sciencedirect.com/science/article/pii/S0377042724000335). Generic electrolyte with two species, centered fluxes and exactly eliminated mean-zero electrostatic potential. Dissipative nonlocal transport, unlike gravitational Vlasov transport or nearest-neighbor diffusion. No biological application or device-parameter optimization. |
| Nonlocal aggregation gradient flow | 8 | [Carrillo, Charles and Choi](https://doi.org/10.1007/s00211-018-0958-2). Overdamped position dynamics driven by a smooth symmetric pair potential; conserved weighted center, dissipative all-to-all interaction. Distinct from conservative point vortices or second-order mechanical lattices. |

The exact field formulas are polynomial of degree two or three, with explicit time dependence in the loading and mesh examples. `models.py` builds their exact sparse monomial representations and separately evaluates the natural physical formulas. The checks verify all 99 initial/shifted-time components exactly, the generalized Langevin energy dissipation identity, the two ionic mass balances and mean-zero Poisson inverse, and the aggregation weighted-center conservation identity. The ionic Poisson equation uses projection onto the mean-zero subspace also on non-neutral rounded states, an explicit smooth extension required by the numerical experiment.

Every new equation has three rational starting states covering different regimes within that mechanism. They are **nested conditions**, not fifteen independent mechanisms. The exact prior support/coordinate procedure distinguishes all five new formulations, with no collision against the frozen previous ledger of 254 coarse signatures; each remains invariant under coordinate reversal, nonzero signed constant coordinate scaling, and time scaling. The resulting count is **259** under that ledger's convention. This is not a claim of inequivalence under arbitrary coordinate transformations or a statistically independent draw from an ODE population.

### Exact tableau inventory

| Ordinary order | Formulas | Broad comparison families |
|---:|---:|---:|
| 4 | 3 | 3 |
| 5 | 10 | 7 |
| 6 | 13 | 10 |
| 7 | 5 | 5 |
| 8 | 9 | 7 |
| 9 | 2 | 2 |
| 10 | 7 | 6 |
| 12 | 3 | 3 |

This reuses the exact rational trajectory inventory, the [independent external formula packet](../erk-accuracy-external-exact-high-orders), the [Feagin](../erk-accuracy-feagin-exact-reconstruction), [Hairer–Ono–Curtis](../erk-accuracy-hairer-ono-curtis-exact-reconstruction), [Baker](../erk-accuracy-baker-exact-reconstruction) and [He–Huang QD](../erk-accuracy-he-huang-qd-exact-reconstruction) reconstructions, plus two literal classical formula controls. The nearby algebraic reconstructions remain explicitly labeled nearby; no finite printed decimal is treated as an exact coefficient. All of the source all-tree order verifications are reused by pinned file hashes. The rational p4–8 baseline conditions are rechecked here exactly.

We conservatively merge common Verner pedigrees (including DVERK and Cooper–Verner), Fehlberg variants, related Huta, Tanaka–Yamashita, Tsitouras–Papakostas, Hairer–Ono, and Dormand families. The order-four comparison contains two standard distinct formula controls rather than three independent historical author lineages. The small p9 and p12 comparison-family counts particularly limit inference. All method comparisons are within the same ordinary order; none is a comparison at fixed stage cost.

## 2. Independent solution reference and measured channels

For each initial state take step sizes \(H,H/2,H/4\), where \(H=1/32\). At the first initial state of each model also solve through time \(8H\), on the two grids \(H,H/2\) (eight or sixteen steps). Reference solutions are independent of the RK tableaux. Every reference segment starts from its specified state or a previously enclosed reference endpoint, not a target RK trajectory.

We construct degree-40 Taylor polynomials at 320-bit MPFR precision. A polynomial \(P(\theta)\), \(0\le\theta\le1\), is interpreted as its exact dyadic coefficient representation. Compute the exact rational residual \(\epsilon=P'-h f(t_0+h\theta,P)\), using polynomial convolution. The maximum sum of absolute residual coefficients across components bounds \(\|\epsilon\|_\infty\) by \(\eta\). Bound the induced infinity norm of the state Jacobian of \(h f\) on the component coefficient-sum box enlarged by a tube of radius \(1/64\) by an exact rational \(L\). If the initial error is at most \(\delta\), the ordinary differential inequality gives

\[
 \|y-P\|_\infty\le(\delta+\eta)e^L
                   \le(\delta+\eta)2^{\lceil2L\rceil}.
\tag{1}
\]

Every resulting error bound is strictly below the tube radius; continuity therefore certifies it over the entire segment. At a segment endpoint, add the exact discrepancy from rounding the summed Taylor coefficients into the next reference center. For every affine guard (positive concentration, positive loading velocity and hysteretic displacement, or ordered mesh spacing), the Taylor coefficient-sum bound and certified error give a strictly positive lower bound on the whole segment. No unverified use of the smooth branch is needed.

There are 45 certified local endpoints and five certified finite-trajectory endpoints. The maximum local reference radius is below \(1.29\times10^{-42}\), the maximum global radius below \(5.35\times10^{-55}\). The alternate Taylor degree/half-step comparison has maximum RMS difference below \(7.61\times10^{-46}\); a separately evaluated physical formula in binary64 DOP853 differs by at most \(1.73\times10^{-15}\). These last two are numerical cross-checks; (1) supplies the actual enclosure.

The intended exact algebraic tableaux are enclosed coefficient by coefficient with Arb. Their round-to-nearest binary significand representations at 11, 24, 53, 113, and 320 bits are certified by interval endpoint agreement; no ambiguity fallback was needed. Rational coefficients use exact-rational MPFR conversion. The independently enclosed exact-coefficient one-step increments differ from their 320-bit evaluations by less than \(8\times10^{-94}\) in every component. We also enclose all 520 exact-coefficient finite-grid endpoints directly, using Arb RK stages and no true-flow solver; maximum displayed enclosure bound is below \(6\times10^{-53}\), less than \(2\times10^{-36}\) relative to the corresponding measured truncation error. Thus the high-precision intended approximation is negligible. The minimum local/global measured truncation-to-reference-radius ratios are greater than \(10^{25}\) and \(10^{31}\), respectively.

For local increments compute successive vector differences: true flow; intended exact tableau at high precision; rounded coefficients at high precision; additionally rounded input at high precision; and actual low-format arithmetic. These separate truncation, coefficient conversion, input conversion's effect on the increment, arithmetic, and total increment error. An idealized once-rounded exact RHS is a separate arithmetic control. The final stored-state error also includes the rounded state addition. The global comparison applies the same successive distinctions to the final state after the complete finite trajectory. Do not add the individual error norms to obtain the total.

The arithmetic is direct Butcher form with separate products and sums in frozen coefficient order, skipping zeros, with row-sum clocks computed in the active format, no fused operations or FSAL reuse. MPFR has 11/24/53/113 significand bits and an unrestricted exponent range; it is not a simulation of any hardware exception behavior. The primary RHS implementation expands the polynomial into a frozen coefficient/monomial program. A second natural formula implementation is tested below.

We obtained **2,340** local intended records and **9,360** local precision records, and **520** global intended records and **2,080** global precision records. All primary phase and stage guards passed. These are repeated numerical comparisons across 52 methods and five equations, not thousands of independent application samples.

## 3. No-fit local and global truncation comparisons

For one same-order matched method pair, define the observed log error ratio \(z=\log_2(E_1/E_2)\) and the predicted log score ratio \(v\). We report skill

\[
                   1-\frac{\sum w(z-v)^2}{\sum w z^2}
\tag{2}
\]

relative to predicting equal errors. It can be negative. It is neither a PCA fraction nor prediction of unnormalized errors between ODEs in different physical units. Within each formulation and broad construction-family pair, average the nested states, steps, precisions and constituent formula pairs; then give family pairs equal weight inside a formulation and give formulations equal weight. Undefined ratio comparisons are excluded with coverage reported; ranking concordance treats predicted ties as half credit and excludes actual ties.

The conventional signed B-series residual is \(e_t=(t!\,\mathbf b^T\boldsymbol\Phi_t(A)-1)/(t!\sigma(t))\). The relative residual is \(r_t=t!\,\mathbf b^T\boldsymbol\Phi_t(A)-1\). Generic norms below use grade \(p+1\). The separate chain descriptor ranks first by higher linear order and then smaller first nonzero relative chain discrepancy; its log magnitude comparison is only made at the same linear order. Signed principal and two-grade predictions evaluate the actual vector contraction through grade \(p+1\), or grades \(p+1,p+2\), respectively. They are problem-aware predictions, not intrinsic scalar scores. The formal RK power series is evaluated in Arb and subtracted from an independent exact rational ODE Taylor recurrence; all 36,729 lower-order component differences enclose zero. This gives the signed rooted-tree contraction without enumerating every elementary differential of high-dimensional systems.

| Order | Conventional L2 skill | Relative L2 | Relative max | Signed principal | Signed two-grade |
|---:|---:|---:|---:|---:|---:|
| 4 | −.2603 | .0841 | .0000 | .9978 | .999999 |
| 5 | .8741 | .9164 | .9400 | .9847 | .9883 |
| 6 | .6437 | .7099 | .7377 | .0255 | .9994 |
| 7 | .6963 | .6820 | .6822 | .8505 | .9985 |
| 8 | .4943 | .6802 | .6936 | .9932 | .999961 |
| 9 | −.7427 | −.7035 | −.9612 | .3902 | .9985 |
| 10 | .5532 | .5516 | .5816 | −.1170 | .9994 |
| 12 | −.8164 | .0177 | −.1295 | .5126 | .9990 |

Magnitude and rank coverage are complete for both signed predictions. The two-grade ranking concordances lie from .978 to 1. The relative normalization improves many lower-order panels, but neither normalization nor norm is universally best. The p9 pair is especially weak evidence for generic scores because it is only one pair. At order twelve the relative norms have good rank concordance (.837) despite weak magnitude skill. At fixed finite trajectory length the global relative-max skills at p5–8 are .954/.730/.823/.729, but only .571 at p10 and .228 at p12; no general endpoint-error ranking follows.

A concrete explanation of the p6 and p10 signed-principal failures is the fast memory mode. At the first generalized Langevin state and largest step, Dormand–Prince 65 (6) and DVERK 65 (6) have observed log2 truncation ratio \(+2.98268\), while their principal contraction predicts \(-17.0542\). The former has linear order seven, so its principal chain contribution vanishes; the nonlinearity contributes only a small grade-seven defect here, while the next linear coefficient sees a rapidly relaxing mode. Likewise Hairer10-nearby has linear order eleven. Against Curtis10 in that cell the observed log2 ratio is \(+4.97520\), the principal prediction \(-17.7512\), and the two-grade prediction \(+4.61056\). These examples explain why even a full signed *principal* profile is not always enough at the step lengths in use. They do not invalidate the asymptotic principal-error theorem as the step tends to zero.

## 4. Coefficient conversion and arithmetic

The first nonzero coefficient-conversion grade and magnitude are computed exactly from the literal rounded tableau at each known format. All these tableaus have order at least four before rounding; a binary coefficient table cannot satisfy every third-order condition since its third chain weight is dyadic, not \(1/6\). The signed leakage contraction through grade three gives a separate problem-aware prediction. The magnitude skill for the first-grade descriptor is conditional on both methods having the same leading grade; different leading grades are ranked asymptotically, not by comparing their raw magnitudes.

| Order | First-grade/magnitude rank | Same-grade log skill | Same-grade coverage | Signed leakage through 3 log skill |
|---:|---:|---:|---:|---:|
| 4 | 1.000 | not resolved | .333 | .9994 |
| 5 | .918 | .868 | .714 | >.9999 |
| 6 | .925 | .840 | .886 | >.9999 |
| 7 | .996 | .850 | 1.000 | >.9999 |
| 8 | .909 | .916 | .857 | .9990 |
| 9 | .828 | .906 | 1.000 | >.9999 |
| 10 | .863 | .964 | 1.000 | .9998 |
| 12 | .722 | .869 | .833 | >.9999 |

Arithmetic predictors below are the small-step direct-Butcher \(K_0\), its known contextual slope/Jacobian energy refinement \(K_{\rm context}\), and the absolute output 1-norm. These scores and their limitations are defined in the [consolidated scorecard](../erk-accuracy-scorecard-synthesis). Our observations are individual realized RNE errors across three states and three steps; they are **not** independent large-sample arithmetic RMS ensembles. Thus the skills should not be read as theoretical expected roundoff energies.

| Order | Expanded RHS arithmetic: K0 / context skill | Natural formula arithmetic: K0 / context skill |
|---:|---:|---:|
| 4 | .005 / .007 | .010 / .028 |
| 5 | .308 / .349 | .283 / .337 |
| 6 | .809 / .824 | .801 / .822 |
| 7 | .874 / .889 | .869 / .888 |
| 8 | .796 / .815 | .783 / .818 |
| 9 | .889 / .916 | .888 / .937 |
| 10 | .259 / .306 | .264 / .348 |
| 12 | .116 / −.017 | .119 / .115 |

No implementation-independent arithmetic winner follows. The absolute output 1-norm performs comparably on several orders, especially where cancellation-prone output weights dominate. For order ten, the context refinement helps modestly, not reliably to the same degree as a known signed truncation profile. For stored-state arithmetic the generic scores frequently have negative skill, and their global endpoint rankings are near chance in most well-conditioned panels. Detailed per-model, leave-one-model-out, format and coverage results are in `summary.json.gz`.

For illustration, the fraction of local records in which actual arithmetic exceeds exact-intended truncation increases sharply with order at moderate precision. Averaged over the five formulations, at q=53 it is 0 for p4/p5, .092 at p6, .404 at p7, .521 at p8, .689 at p9, .708 at p10 and .852 at p12. At q=113 it is zero except .015 at p12. At q=11 it is essentially one throughout. These are properties of this frozen small-step experiment, not universal choices of precision for ODE solving.

### The same mathematical RHS, different floating-point results

The second RHS implementation evaluates the natural memory-mode, hysteretic, mesh-flux, ionic-potential/flux, or pair-force expressions directly; it is algebraically the same polynomial. Exact rational input checks verify this identity in the sampled states, and every pair of high-precision format-rounded-tableau increments agrees to within \(2.21\times10^{-94}\). The low-precision arithmetic differs materially; the medians of the natural-form / expanded-form arithmetic error over positive pairs are about .33–.36 for the moving mesh, .74–.75 for ionic transport and .47–.59 for aggregation (depending on q). The simpler memory and loading formulas have median one. Comparing the induced arithmetic method ordering, concordance between the two RHS expressions is .656/.708/.704/.882/.730/1/.738/.726 for p4/5/6/7/8/9/10/12. More than one quarter of many same-order independent-pedigree rankings change. This is not a preference for the expanded or natural expression in every case.

The experiment gives one particularly clear failure of a physical guard. With the Tanaka–Muramatsu–Yamashita order-seven output (`TanYam7`), q=11, the third moving-mesh initial state and largest step, both RHS expressions keep every stage mesh valid (minimum stage guard \(51/1024\)). The expanded-form output has minimum positive gap \(45/1024\), while the natural flux-form output has a negative fourth gap \(-65/512\). The high-precision rounded-coefficient and intended-coefficient calculations both retain positive gaps. This one arithmetic-dependent invalid output is explicitly excluded from numerical ratio comparisons and retained in `physical-guard-diagnostic.json`; the other 9,359 natural-form records pass. It illustrates why discrete coefficient conditioning, RHS implementation, stage error and a constrained physical state's validity cannot be identified with a scalar stability-polynomial property.

## 5. Reproduction and scope

Run `reproduce.sh /path/to/ai-generated/research` with Python, SymPy, SciPy, NumPy, gmpy2/MPFR and python-flint (Arb). The script regenerates equations and exact structural audit, pins and checks prior exact tableau inputs, rebuilds all references, performs every local/global/alternate-RHS calculation, verifies exact algebraic endpoints, and regenerates the summary and the independent whole-model replay. No external download or compiler build is used. The compressed data are the actual error and certificate records, not a collection of raw workspaces. The `cache/` directory and human-readable timing logs are transient.

The independent replay uses the entire moving-mesh block (all 52 methods, 468 local records, 104 finite-grid records, and its alternate-RHS failure). It checks the reconstructed data against the archived records. Source model and tableau input hashes are retained. The scope is finite smooth polynomial ODE integration at fixed time horizons. No continuum discretization-convergence, stochastic integrator, adaptive work, full nonsmooth event, universal application-population, or new Lean theorem claim is made.
