# Stiff, similarity and curvature IVPs: binary chart covariance versus the error metric

This holdout adds three independently formulated, source-traced mathematical ODE mechanisms to the earlier application atlas. It also isolates a distinction that matters when evaluating accuracy measures: **changing units can change how errors are ranked even when the numerical trajectories themselves are exactly unchanged as physical vectors**.

## 1. Frozen model coverage

All initial states and step sizes were frozen before solving, are exact dyadic inputs at every tested precision, and lie on regular local IVP branches. These are not optimized physical designs, full boundary-value solutions or a distribution of all practical ODE workloads.

| Mechanism | Source and mathematical formulation | Nested states |
|---|---|---:|
| ROBER stiff mass-conserving quadratic IVP | [INdAM-Bari IVP Testset description, II.10.1](https://archimede.uniba.it/~testset/report/rober.pdf). Use its standard abstract reaction-rate vector field, but nearby positive dyadic states rather than the official zero-intermediate initial condition. The primary stored variables are \(z=(u,2^{14}v,w)\), with \(u+v+w\) conserved. | 3 |
| Falkner–Skan similarity IVP | [Equation (7) in the analytic solution paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC4032703/) and [Yang–Chien](https://doi.org/10.1137/0129047). First-order form \(x'=u,\ u'=v,\ v'=-xv-(1-u^2)/2\). Test regular finite similarity-coordinate IVPs, not a claimed boundary-value solution. | 3 |
| Homogeneous unnormalized SU(2) Ricci flow | [Das–Prabhu–Kar, (27)–(29)](https://arxiv.org/pdf/1108.0526), with the higher-curvature correction zero and Milnor structure constants all \(-2\). Formula \(A'=4((B-C)^2-A^2)/(BC)\), and cyclic permutations. Positive metric branch, anisotropic and axisymmetric states. | 3 |

The catalogue also identifies the unscaled physical ROBER chart \((u,v,w)\) as a **related coordinate control**, not a fourth mechanism. The conservative rational/analytic signature audit accepts three new noncolliding signatures, increasing the prior ledger from 264 to 267. The two ROBER charts have precisely the same frozen signature. A support signature is not a claim of independence under all possible conjugacies, and changing parameters, initial states or units does not multiply the mechanism count.

The model source explicitly records the formula provenance, exact guards, dyadic regimes and mathematical transformations. Symbolic checks verify the ROBER mass invariant and chart conjugacy, the Ricci round-metric solution and pair-difference identity, and the Falkner–Skan linear branch. The largest initial-point magnitude of \(h\) times the fast ROBER eigenvalue is approximately \(0.758\) (the other nonzero eigenvalue has magnitude about \(1.17\,10^{-5}\)); this is initial-point context only, not a complete nonlinear stability certificate. In particular the short explicit runs do not constitute a solution of the official very-long-horizon stiff benchmark.

## 2. References and accuracy channels

The 52 exact or algebraically certified tableaux from the memory/electrodiffusion holdout are reused without modification. Their orders are \(4,5,6,7,8,9,10,12\), with distinct-family counts \(3,7,10,5,7,2,6,3\). All primary runs use the same documented direct Butcher evaluation and the identical algebraic RHS expression at MPFR precisions \(11,24,53,113\) bits. All three models are rational functions: the exact-once-rounded RHS oracle evaluates on exact dyadic arguments over \(\mathbb Q\), then rounds only once.

For each state, local steps are \(H,H/2,H/4\); global runs from the first state use 8 or 16 steps to \(8H\). The base steps are \(H=2^{-14},2^{-4},2^{-7}\) respectively.

Reuse the validated analytic Taylor residual/tube construction: a degree-48 dyadic candidate, interval derivatives to degree 36, real Taylor remainder, interval Jacobian tube and explicit Grönwall bound. This supplies enclosures for the actual flow, not just agreement of two numerical solvers. The independent DOP853 comparison catches gross transcription errors but is not the reference certificate. Ten mass-invariant enclosures and two exact-flow calibration branches passed. The maximum local reference radius is \(1.252\,10^{-55}\), global \(4.508\,10^{-58}\); minimum intended truncation separation from the reference and exact-tableau enclosure floor is \(8.48\,10^{34}\) locally and \(3.39\,10^{35}\) globally.

| Channel | Valid records | Guard/other failures |
|---|---:|---:|
| Intended local truncation | 1404 | 0 |
| Local finite-precision records | 5611 of 5616 | 5 |
| Intended global truncation | 312 | 0 |
| Global finite-precision records | 1248 of 1248 | 0 |
| Signed lower-order component checks | 10017 | 0 |
| Exact-once RHS oracle, attempted valid formats | 5611 | 0 |

The five excluded local formats are all 11-bit TanYam7-family runs at the strongest ROBER state. Explicit tracing shows an **output** positivity violation, not an interior-stage violation: four exact rounded-coefficient maps already violate output positivity (interval-certified), of which three native solves also fail. Another native solve fails although its rounded-coefficient high-precision map was positive. One native solve accidentally returns a positive endpoint although the rounded-coefficient map is negative. This is why coefficient-quantization and arithmetic failures must be recorded separately. No failure is silently counted as a large ordinary error or discarded from the coverage ledger.

The truth channels remain distinct:

- truncation: intended exact-tableau RK increment/endpoint versus the exact flow;
- coefficient leakage: exact rounded-coefficient map versus intended map;
- arithmetic: finite-precision result versus exact rounded-coefficient map, with increment and stored result distinguished;
- total: actual finite-precision increment or stored endpoint versus the exact flow.

The same no-fit, equal-mechanism and equal-constructor-pair comparisons as in the earlier packet give signed two-grade local truncation magnitude skill from \(0.9123\) to \(0.9963\), with ranking concordance \(0.9630\) to \(1\), across the eight orders. Single principal-order contraction skill ranges from \(-1.8222\) to \(0.9838\) and fails notably for orders nine and twelve in this small panel. Static conventional/relative norms are not uniformly ordered by predictive value. The arithmetic energies remain much weaker and less consistent, especially for stored-state and global errors. The exact same RHS evaluated natively versus once-rounded also changes arithmetic rankings. These are within-panel observations, not fitted universal performance estimates.

## 3. Exact covariance under binary unit changes

Let
\[
                     D\coloneqq\operatorname{diag}(1,2^{14},1).
\tag{1}
\]
The scaled expression is evaluated as \(Df(D^{-1}z)\), using **the same physical RHS evaluation operations** surrounded by multiplication and division by exact powers of two. In exact arithmetic, affine covariance of RK stages and the output is immediate by induction, for any tableau.

The same induction is exact for binary round-to-nearest-even with no overflow, underflow or exponent clipping. For any representable binary scale \(2^k\), rounding satisfies
\[
                  \operatorname{RN}_q(2^k x)
                   =2^k\operatorname{RN}_q(x).
\tag{2}
\]
Indeed the ordered significands and midpoint-tie parity are unchanged by an exponent shift. Stage weighted sums, the increment and the final stored addition commute componentwise with \(D\). The surrounding RHS transformations are exact, so this holds also for each rounded RHS evaluation. The once-rounded exact RHS oracle commutes by the same identity. It holds for the specified evaluation order and scale/unscale expression; arbitrary algebraically equivalent evaluation DAGs need not have this property.

The companion replay checks exact rational equality of paired physical and scaled increments, stored outputs and guard statuses, not just numerical closeness:

- 468 intended single-step pairs plus 4 formats each of rounded-coefficient high evaluation, native evaluation and the exact-once oracle, for 6084 step pairs.
- 1248 trajectory step pairs per evaluation mode, with the intended mode and 4 formats each of rounded-coefficient high and native evaluation, for 11232 step pairs.

All **17316** pairs pass. The shared guard-invalid cases also map exactly. There is no claim of arbitrary coordinate-invariant floating-point arithmetic.

## 4. Absolute RMS is a metric choice, independently of implementation

In both charts the same physical error vector \(e\) is obtained, but the two reported absolute RMS norms are
\[
         \left(\frac{e^\top e}{3}\right)^{1/2},
                  \qquad
         \left(\frac{e^\top D^\top D e}{3}\right)^{1/2}.
\tag{3}
\]
The second weights the intermediate-coordinate error more heavily. Across local intended truncation records, the ratio of scaled to physical norm ranges from 15.97 to 13375.91; the median of the three state medians is 11671.27. For stored arithmetic the corresponding medians are much smaller and precision-dependent because final state rounding changes the component errors. The same metric transformation does not multiply every method's error by the same factor.

A particularly clear **certified reversal** occurs in the strongest ROBER state \((u,2^{14}v,w)=(1/8,1,7/8)\), at \(h=H/2\). Both methods below have order five:

| Tableau | Scaled-coordinate local truncation RMS | Physical-coordinate local truncation RMS |
|---|---:|---:|
| Fehlberg 5 | \(6.62943\,10^{-10}\) | \(4.15200\,10^{-11}\) |
| Dormand–Prince 65 (5) | \(2.37227\,10^{-8}\) | \(1.94585\,10^{-12}\) |

Fehlberg wins the scaled norm by about 35.8 times; Dormand–Prince wins the physical norm by about 21.34 times. From the exact rational interval bounds, both margins are rigorously at least 21.337 times. This is an intended-tableau truncation reversal, not caused by coefficient inaccuracies or roundoff. At 53 bits the total and stored-total channels reproduce the large reversal. For a distinct arithmetic-only example, the local stored arithmetic RMS of DVERK 65 (6) versus TanYam7 embedded at state zero, \(H/2\) and 113 bits has a certified reversal margin of at least 76.000 times in both directions, even though the physical trajectories commute exactly under the change of units. These strongest observed reversals are illustrative, not estimates of typical advantage.

### A pointwise metric-invariant partial order

For two fixed error vectors \(e,f\), define their squared-component differences
\[
                         d_i\coloneqq e_i^2-f_i^2 .
\tag{4}
\]
Under a positive diagonal scale \(\operatorname{diag}(s_i)\), their squared norm difference is proportional to \(\sum_i s_i^2 d_i\). Therefore:

- If every \(d_i\le0\) and at least one is strict, \(e\) has smaller absolute RMS under every positive diagonal rescaling, and conversely if all signs are reversed.
- If the \(d_i\) have both signs, one can obtain either strict ordering by concentrating a sufficiently large positive weight on the corresponding coordinate. Even integer powers of two suffice, provided the no-clipping arithmetic scope is maintained.

This is a characterization of pointwise diagonal-metric comparability, not a new intrinsic total ordering of tableaux.

To prevent inferences from unresolved differences, component absolute errors are enclosed by
\[
 \left[\max(0,|\widehat e_i|-\rho),\ |\widehat e_i|+\rho\right],
\tag{5}
\]
where \(\widehat e_i\) is the exact rational difference of the dyadic centers and \(\rho\) bounds the relevant reference or exact-RK-map discrepancy. The intended reference increment is formed by exact rational subtraction of the stored reference center and initial state. Likewise the stored-arithmetic baseline uses the exact rational sum of the initial state and the high-precision increment. A factor of two times the upward-rounded positive binary64 radius covers conversion and sums of reported radii; the error centers themselves are not rounded to binary64. Summing squared interval endpoints with the relevant exact diagonal weights gives exact norm comparison bounds. No unresolved interval is declared dominance or a reversal.

The resulting finite matched **different-constructor-family formula** pair counts (not independent samples) are:

| Comparison channel | Pairs | Certified incomparable | Certified strict reversals between the two chosen norms |
|---|---:|---:|---:|
| Local intended truncation | 1692 | 429 (25.4%) | 27 |
| Local increment arithmetic, 11 bits | 1658 | 997 (60.1%) | 275 |
| Local increment arithmetic, 24 bits | 1692 | 1010 (59.7%) | 276 |
| Local increment arithmetic, 53 bits | 1692 | 957 (56.6%) | 285 |
| Local increment arithmetic, 113 bits | 1692 | 1006 (59.5%) | 271 |
| Global arithmetic, 11 bits | 376 | 274 (72.9%) | 224 |
| Global arithmetic, 24 bits | 376 | 279 (74.2%) | 200 |
| Global arithmetic, 53 bits | 376 | 268 (71.3%) | 118 |
| Global arithmetic, 113 bits | 376 | 275 (73.1%) | 39 |

The remainder includes certified dominance and unresolved comparisons (reported separately in the receipt). In particular, stored totals at very low precision often have equal rounded components, and our conservative intervals may not resolve them. These are not automatically orderings, nor evidence that arithmetic and total errors have the same rankings.

For nonzero component scales \(y_i\), the relative error vector \((e_i/y_i)_i\) instead commutes with positive diagonal changes of units. This identity is checked in exact rational arithmetic on all 11670 local and 1352 global component-error centers. It explains one possible problem-conditioned dimensionless normalization when such scales are meaningful. It is not universal at zeros, invariant under arbitrary coordinate transformations, or a tableau-only descriptor. In particular, no nonzero norm can be homogeneous and invariant under every invertible linear coordinate transform without a prescribed metric (already uniform scaling contradicts this). Physical units, the norm on the state/observable space and the actual error vector must be distinguished when comparing accuracy.

## 5. Reproduction

Run the companion script from this directory, with Python dependencies in the environment listed in environment.txt and the earlier research directory as its source argument. It verifies all pinned input hashes, regenerates the catalogue, exact reference/interval records and all observations, and tests the expected reference, primary, structural, guard and covariance receipts. It also checks the canonical raw-data hashes; no duplicated large raw cache is part of this packet. Binary chart and componentwise metric arguments independently audited. The same final source was run repeatedly with byte-identical receipt hashes in the pinned environment.

This is a numerical experiment with rigorous local reference and component interval checks, together with an exact covariance argument. It is neither a native Lean proof nor a universal claim about the distribution of ODE problems, the most useful normalization of a real physical system, or the superiority of one RK tableau.
