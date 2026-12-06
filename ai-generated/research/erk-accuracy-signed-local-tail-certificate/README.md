# Certified signed local error without rooted-tree enumeration

The intrinsic [nonlinear analytic envelope](../erk-accuracy-nonlinear-analytic-envelope/) is a worst-case statement over a class of vector fields. Here the **actual** vector field and initial state are given. Its elementary differentials may cancel, so retaining their signed aggregate is important. This packet proves and tests a practical way to enclose the signed local error across a step-size interval. It does not introduce a new intrinsic score or claim a stage-count or Lean-formalized result.

## Mathematical results

Ordinary truncated vector power-series arithmetic gives the retained stage states and exact-flow coefficients, without enumerating rooted trees. Substitute those **signed** state polynomials into the vector field itself. The resulting slope polynomials include one additional exact grade; only the omitted input tails require a scalar multilinear derivative majorant.

For a polynomial vector field and retained stage/flow degree \(N\), the difference between the enriched signed error polynomial and the actual local error starts in degree \(N+2\). The proof constructs a rigorous nonnegative coefficient-mass bound \(J\) at a chosen radius \(r\). At any smaller real step \(h\), the error in the signed polynomial is at most \(J(|h|/r)^{N+2}\). Signed stage contributions and exact-flow coefficients are combined *before* applying the norm. All finite series operations have arithmetic operation counts polynomial in the retained degree and supplied polynomial monomial inventory.

There is a particularly simple a posteriori bound for the true-flow tail. If \(S\) is the mass of the retained displacement coefficients, \(V\) the omitted-grade mass of its one-step formal integral enrichment, and \(g\) the nonnegative Taylor derivative majorant, the sole inequality
\[
 V+\frac{r}{N+2}\bigl(g(S+U)-g(S)\bigr)\le U
\]
certifies convergence of the formal flow and bounds its omitted mass by \(U\). This follows by induction on finite coefficient sums, **without initially assuming their convergence**. It does not require a fixed normalized radius restriction. For the cubic fields used here it is a scalar cubic inequality, checked exactly after outward coefficient bounding. This also provides a simpler fixed-step option: evaluate the RK increment directly, then bound only the true-flow tail.

The same formal degree induction applies to arbitrary implicit tableaux when the simultaneous stage-tail inequalities admit a nonnegative supersolution. It certifies the analytic branch at the origin, not global uniqueness of implicit stage solutions or success of a stage iteration. A separate exact scalar regression on \(y'=1+y^2\) verifies this implicit midpoint specialization.

See THEORY.md for all definitions, proofs and caveats. The composition inequality, explicit stages, exact-flow absorption, enriched tail exponent, convergence supersolution and implicit analytic-branch extension were independently audited.

## Frozen polynomial validation

The primary panel is exactly the 52 intended exact method entries of orders 4–12 from [memory-electrodiffusion holdout](../erk-accuracy-memory-electrodiffusion-holdout/), on the same five benign polynomial formulations, three initial states and three step sizes each. Thus there are 2,340 method/design records, not 2,340 independent ODEs. No new trajectories or application census entries are claimed. The exact/algebraic tableau source and existing independent rational Taylor-tube reference enclosures are pinned. The reference endpoints are used **only for evaluation**, not to select or form the certificate.

The certificates use physical Euclidean RMS norms for the signed centers and \(\ell^1/\sqrt d\) for their rigorously bounded tails. All recorded interval endpoints are rounded outwards to exact binary64 endpoints; the replay verifies the conversion. Each of the six variants at each of seven frozen depths contains its independently reconstructed reference error interval, rather than only matching a numerical midpoint.

Number of certificates whose upper/lower norm-bound ratio is at most 1.01 (out of 2,340 at each retained degree):

| Retained degree \(N\) | Scalar coefficient majorant | Actual signed stage/flow tails, retained center | Joint signed tail, retained center | Enriched signed polynomial | Reuse largest radius | Direct RK point |
|---|---:|---:|---:|---:|---:|---:|
| \(p\) | 0 | 0 | 0 | 9 | 4 | 120 |
| \(p+1\) | 0 | 6 | 38 | 727 | 710 | 1,170 |
| \(p+2\) | 0 | 673 | 1,279 | 1,737 | 1,734 | 2,111 |
| \(p+4\) | 143 | 2,158 | 2,293 | 2,303 | 2,303 | 2,339 |
| \(p+6\) | 690 | 2,331 | 2,340 | 2,340 | 2,340 | 2,340 |
| \(p+8\) | 1,211 | 2,340 | 2,340 | 2,340 | 2,340 | 2,340 |
| \(p+12\) | 1,834 | 2,340 | 2,340 | 2,340 | 2,340 | 2,340 |

The scalar baseline uses the actual retained stage coefficient norms but bounds their composition by the positive scalar derivative polynomial, plus the universal flow tail. The signed-low version substitutes actual stage-state polynomials into the actual field and uses the refined exact-flow tail, still evaluating only the low-degree error center. Joint-low combines both signed finite tail polynomials before taking norms. The enriched version evaluates the whole available signed polynomial and bounds only the unresolved perturbations. The reuse version takes the same enriched coefficient polynomial and largest-radius tail, then scales by the prescribed power for smaller steps. Direct RK point uses only the exact-flow enrichment and tail.

All six variants passed 16,380 reference-error containment checks each (98,280 in total). The displacement and relative-increment intervals each passed 16,380 containment checks; principal and two-grade values independently agree with the archived values. These are repeated depth checks of the same frozen design, not additional independent observations. All 2,340 archived local-error magnitudes agree with the new independent point evaluation. The table demonstrates the value of retaining actual cancellations. The simplest fixed-step option is the tightest on this panel; the full signed-series option has the additional benefit of one bound reusable across the step-size interval.

## No prescribed normalized radius

The a posteriori supersolution is tested separately on all 900 method-independent original flow/depth designs. All certify; the median tail bound ratio to the prior normalized absorption certificate is \(1+2^{-40}\) (the bisection tolerance), with minimum approximately 0.999887. Every displacement interval contains its archived independent reference.

A second, frozen stress comparison reuses the **existing** 8H endpoint enclosures at the original first state of each of the five polynomial models. It evaluates a single intended mathematical RK step of size 8H, not a new reference trajectory or a global RK solve. Three of the five normalized radii are greater than one, so the earlier sufficient normalized-radius theorem is unavailable. The new certificate nonetheless validates:

| Model | Former normalized radius | First certified retained degree | First degree where all 52 error intervals have ratio ≤1.01 |
|---|---:|---:|---:|
| Exponential-memory GLE | 4.0625 | 20 | 20 |
| Positive-branch Bouc–Wen | 0.57547 | 4 | 20 |
| Moving-mesh equidistribution | 2.64917 | 6 | 24 |
| Periodic ionic electrodiffusion | 1.94010 | 4 | 20 |
| Nonlocal aggregation gradient | 0.69580 | 4 | 16 |

There are 48 certified flow/depth cells out of 55, and all 2,496 associated method/depth enclosures contain their independent reference intervals. All 260 actual one-step tableaux/field designs satisfy the archived physical stage guards. The seven unresolved low-depth cases are reported, not silently dropped or interpreted as nonexistent flows. This is an empirical demonstration of a less restrictive certificate, not a claim that every Taylor IVP admits an inexpensive certificate at arbitrarily large steps.

The separate implicit midpoint scalar regression uses the exact analytic branch at \(h=1/2\), retained stage degree three and a rational slope-tail supersolution \(1/48\). The actual increment \(0.535898384862245\ldots\) lies between the certified endpoints \(0.5338812934027777\) and \(0.5366753472222223\).

## Reproduction and storage

Run `bash reproduce.sh` here (or pass the absolute research directory). Python 3, gmpy2 2.3.2 / GMP 6.3 / MPFR 4.2.2, and python-flint 0.9.0 are used; interval precision is 448 bits. The script checks the pinned source files, runs independent complete-model shards, and verifies their canonical row hashes plus the secondary raw hash against the two compact expected JSON files. It does not commit a duplicate multi-megabyte raw data archive. To keep generated raw records, pass `--out` directly to signed_tail.py or posterior.py. The large input references remain versioned in their original packets. The independently verified primary shard hashes are frozen before integration, and the modular replay was checked again on the complete GLE shard after refactoring.

Scope: this is a conditional exact local-error certificate for a supplied analytic polynomial IVP, not a universally predictive static error norm. At one given step size, direct evaluation plus a true-flow tail is natural. A reusable signed polynomial is useful for understanding grade cancellations or evaluating an entire range of step sizes; it costs more. It gives no claim about arithmetic roundoff, actual nonlinear solver convergence, accumulated global error, or a preferred problem-independent method ranking.
