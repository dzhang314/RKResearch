# Signed local-error certificates for nonpolynomial and smooth vector fields

This packet extends the [polynomial signed local-error certificate](../erk-accuracy-signed-local-tail-certificate/) to nonpolynomial vector fields. Ordinary vector power-series arithmetic evaluates the actual field and tableau without enumerating rooted trees. The goal is a rigorous enclosure of the **signed, problem-conditioned mathematical local error**, not a new intrinsic RK metric.

## Two ways to certify nonlinear composition

**Analytic coefficient majorants.** Build a positive multivariate power-series majorant by following the actual expression for the vector field. At each elementary operation retain the signed constant, but bound nonconstant coefficients by a positive series. For example, a centered argument with constant \(c\) and positive majorant \(G\) has exponential majorant \(e^c(\exp G-1)\). Products, reciprocals, square roots, logarithms, and sine have equally direct formulas. Evaluate the actual signed composition through degree \(M\); the tail of the positive expression majorant bounds what remains. Outward evaluation uses a single fixed majorant for both the full scalar value and its finite coefficients. This avoids the invalid subtraction of unrelated upper bounds.

A first variant bounds the unknown total state tail by allowing its full magnitude in every coordinate. The natural refinement respects the \(\ell^1\) constraint: the positive expression has coordinatewise nondecreasing gradients, so the change is at most the total perturbation times the largest partial derivative at the enlarged box corner. First-order dual jets compute this bound, without enumerating derivative tensors. The refinement is tested on the same panel as the first variant and is asymptotically sharp for the positive majorant's own \(\ell^1\) perturbation simplex, not necessarily for the true vector field.

**Real weighted Taylor tubes.** There is a simpler real-domain alternative. Bound the ordinary finite Taylor remainder of the composition on the retained state polynomial, using interval derivatives on a real partition. Bound the state Lipschitz constant on its verified tube. For a flow polynomial through degree \(N\), let \(V\) bound the integrated residual with weight \(\theta^{N+1}\), where \(\theta=h/r\). A nonnegative radius \(U\) satisfying
\[
 V+\frac{rL_U}{N+2}U\le U,\qquad rL_U/(N+2)<1
\]
certifies the exact flow by a contraction in the corresponding weighted uniform norm. This requires only a finite number of real derivatives and a Lipschitz bound, not absolute convergence of the Taylor series at the proposed step. The same weighted stage induction gives the RK portion of the certificate.

Both methods combine actual signed RK and exact-flow polynomial coefficients before taking norms. If the retained state degree is \(N\) and retained slope-composition degree \(M\ge N\), the remaining bound consists of two terms scaling at smaller steps by \((h/r)^{N+2}\) and \((h/r)^{M+2}\). Exact stage clocks are used without adding artificial time uncertainty. For one specified step, direct evaluation of the intended RK increment eliminates the stage remainder altogether; the exact-flow certificate suffices. The full signed polynomial, by contrast, can be reused throughout the step-size interval.

Complete derivations and scope are in THEORY.md. An independent mathematical audit passed the expression majorants, same-series tail subtraction, both state perturbation estimates (including asymptotic gradient sharpness), stage and flow degree indexing, weighted contraction, smaller-step scaling, and the smooth-flat regression.

## Frozen validation

The existing four [analytic nonpolynomial holdout](../erk-accuracy-analytic-nonpolynomial-holdout/) fields provide 12 original initial states and 36 existing step/state designs. Reuse the exact 52-method catalog, orders 4–12, and independently certified archived reference endpoints. There are no new ODE trajectories or application census entries. All coefficients and branch evaluations use outward 448-bit Arb; the physical Euclidean RMS norm is bounded using the signed vector center and \(\ell^1/\sqrt d\) remainder.

Freeze retained degrees \(N=p,p+2,p+4,p+6\) and slope-composition degree \(M=2N+4\). This gives 168 method-independent base-state/absolute-degree flow cells. All tails are computed at the original largest step and reused at the two smaller steps. Direct-point certificates cover all 1,872 intended method/design records. The full signed-polynomial study is a bounded subset of 288 existing records, one representative per order selected before testing. This is not a random or population-representative method sample. See DESIGN.md and GRADIENT-DESIGN.md.

All three methods certified every one of the 168 base-state/degree flow cells. Each method passed 504 displacement interval containment checks, 7,488 direct-point error interval containment checks and 1,152 signed-polynomial error interval containment checks. That is 25,920 local-error containment checks across the three methods, repeated depths included. These reference intervals are not used to choose the certificate. The prior analytic workload established that the frozen mathematical point evaluations obey the physical stage guards; the present analytic/domain tests do not assert all application-specific affine guards throughout an arbitrary enlarged tube.

Number of norm enclosures with upper/lower ratio at most 1.01:

| Retained degree | Analytic whole-box direct (1872) | Analytic gradient direct (1872) | Real weighted direct (1872) | Analytic whole-box signed (288) | Analytic gradient signed (288) | Real weighted signed (288) |
|---|---:|---:|---:|---:|---:|---:|
| \(p\) | 17 | 32 | 33 | 0 | 1 | 1 |
| \(p+2\) | 1,426 | 1,526 | 1,534 | 178 | 191 | 194 |
| \(p+4\) | 1,853 | 1,860 | 1,861 | 281 | 283 | 284 |
| \(p+6\) | 1,872 | 1,872 | 1,872 | 288 | 288 | 288 |

The refined analytic bound substantially reduces the earlier conservatism. Across the 168 flow cells, the analytical whole-box enriched remainder divided by the real weighted remainder has median 2.38596 and range 1.42637–2.75707. The refined analytic remainder divided by the original analytic remainder has median 0.48825 and range 0.36323–0.71212. After respecting the \(\ell^1\) constraint, its ratio to the real weighted remainder is just **1.01800 at the median**, with 90th percentile 1.06961 and maximum 1.58231. This is an internal theory-driven refinement on the same panel, not evidence from an additional independent holdout. None of these diagnostic ratios is a fitted score or a general sharpness theorem.

## Comparison with a posteriori Taylor integration

The reference proof in the earlier analytic workload uses a high-degree Taylor candidate, rigorous real Taylor residual remainders and a Lipschitz tube with Grönwall's inequality. Its endpoint references are independent of the low-degree certificates here. The present weighted flow estimate is an application of familiar validated Taylor/Picard and defect-estimation ideas, not a claim of new validated-integration theory.

For a like-for-like comparison use exactly the same positive integrated-residual bound \(V\) and verified state tube derivatives. The standard unweighted sufficient condition \(V\exp(rL_U)\le U\) certifies the same retained flow polynomial. It also succeeds on all 168 cells. Its bound on the retained flow tail divided by the weighted one has median **1.12491**, range 1.01633–1.28413. The improvement follows from integrating the known order of vanishing, rather than treating its residual as an arbitrary time-dependent error. No claim is made that this beats a full adaptive validated Taylor solver: such solvers can also exploit weighted defects, higher Taylor models, subdivision and step/degree adaptation. The analytic coefficient certificate additionally proves absolute series convergence; the real tube certifies only the real IVP, potentially in cases without that convergence.

A small exact synthetic control makes the distinction non-vacuous. For the smooth nonanalytic scalar field \(f(y)=1+e^{-1/y^2}\) on \(y>0\), continued by \(1\) for \(y\le0\), the formal solution at zero is exactly \(y(t)=t\), and forward Euler's local error has *every* Taylor coefficient zero. Nevertheless at \(h=1/4\) the exact error is strictly positive. The real weighted proof with \(N=4,M=12\) gives the rigorous interval
\[
 \frac{e^{-64}}8\ \le\ y(1/4)-1/4\
 \le\frac{72e^{-16}}{71\cdot56}.
\]
The endpoints are approximately \(2.00476\cdot10^{-29}\) and \(2.03786\cdot10^{-9}\). This is a finite-smoothness regression, not an application or new method count; see THEORY.md and flat-control.py.

## Reproduction

Run `bash reproduce.sh` in this packet (or pass its absolute research directory). It regenerates the deterministic raw data and verifies its canonical SHA-256 and complete compact summary against expected.json, then runs the independent smooth-flat regression. The exact intended tableau inventory, analytic expressions, reference file, and shared prior certificate code are pinned. Python 3, gmpy2 2.3.2 with GMP 6.3/MPFR 4.2.2, python-flint 0.9.0, and 448-bit Arb are used. The large raw numerical data need not be committed; use `--out` on replay.py to keep a reproducible gzip artifact.

Scope: rigorous local mathematical error on supplied fields and initial states, no intrinsic accuracy score change, no floating-point execution prediction, no new application count, no accumulated-error or universal performance claim, and no Lean formalization in this packet.
