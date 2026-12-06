# Four source-traced analytic nonpolynomial RK workloads

This is a frozen held-out comparison, not a search for favorable model parameters or a claim to sample a population of ODEs. It extends the previous polynomial, geometric and continuum panels with four structurally different normalized analytic mechanisms:
- Expanding scalar-field/dust FLRW dynamics: the Friedmann constraint is eliminated on the expanding square-root branch, with an exponential potential and feedback of the state-dependent Hubble factor.
- Thermistor-capacitor feedback: reciprocal-temperature exponential conductance drives Joule heating and electrical discharge.
- Reversible lumped electrochemical interface: concentration-dependent exponential charge transfer and double-layer charge balance.
- Smooth viscoplastic loading/hardening: activated sinh of stress divided by evolving deformation resistance.

The catalogue gives the exact formulas, states, branch guards, and primary-source links. These are illustrative dimensionless specializations, not fitted physical data. Three initial states and multiple step sizes per model are nested regimes, never separate equation counts. The unchanged affine-exponential structural grammar recognizes the charge-transfer formulation as one additional noncolliding signature (ledger 259→260, signed coordinate/time rescaling and permutation replay pass). FLRW's state square root and the two non-affine exponential compositions exceed that grammar; they receive **no** additional signature credit. The four source-traced formulations are tested nonetheless. The four scalar exact-flow controls are reference calibration tests only, not applications.

## Reference and numerical protocol

A degree-48 dyadic Taylor polynomial P in normalized time θ is merely a candidate. Its residual R=P′−h f(t₀+hθ,P) is bounded on each dyadic subinterval of [0,1] by real Taylor's remainder formula through degree 36. Arb series at its midpoint enclose the derivative coefficients through degree 35; Arb series whose constant coefficient encloses the entire subinterval enclose the coefficient of degree 36 at every point of that interval. The sum of absolute upper bounds times the corresponding halfwidth powers is an exact rational upper bound η on the residual sup norm. No convergence of an interval Taylor series is assumed. All rational operations, including conversion of Arb upper endpoints to exact dyadics, are exact.

On the tube of fixed radius τ=1/64 about P, interval first-order dual jets bound the state-Jacobian sup norm (L/|h|) over the whole time interval. The box is centered at P(0), with each radius equal to the sum of the absolute nonconstant polynomial coefficients plus τ. Denominator and positive-root branches are validated by the interval compositions. For incoming initial uncertainty $r_0$ the rational bound is
\[
2^{\lceil 2L\rceil}\bigl(r_0+\lVert P(0)-\mathbf y_0\rVert_\infty+\eta\bigr).
\]
This majorizes the true sup error by Gronwall, since ln 2>1/2. Its strict inequality below τ gives a first-exit bootstrap and continuation. An affine physical guard is checked on the entire resulting error tube; exact endpoint-rounding displacement is added before chaining. Try 1,2,4,8,16 residue subdivisions, or halve the physical step if needed (depth≤5). Candidate coefficients are chosen by 448-bit Arb and rounded to 320-bit MPFR in Taylor recurrence. The rigorous bound does not depend on that candidate choice.

All 36 local and four global reference endpoints are certified (37 and 64 physical segments respectively); maximum local radius 1.463×10⁻⁵⁶, maximum global radius 2.697×10⁻⁵². On four exact scalar-flow calibration problems the independently enclosed exact flows lie inside their certified radii. DOP853 endpoint RMS discrepancies ≤4.56×10⁻¹⁶ are gross independent checks only. The reference JSON regenerated identically. The proof and oracle procedure received independent mathematical peer audit.

Method metadata and exact/rounded tableau intervals are pinned to the earlier published memory-electrodiffusion holdout. This reuses all 52 already checked methods, eight orders (4,5,6,7,8,9,10,12), with 3,7,10,5,7,2,6,3 distinct constructor families respectively. It is not a newly enlarged method sample. For direct Butcher evaluation use row-order summation, recomputed $\mathbf c=A\mathbf 1$ at that precision, and the actual analytic RHS expression in `models.py`. The MPFR mantissa format widths are 11,24,53,113; the exponent range is MPFR's, not IEEE's. All starting states and steps in this panel are exactly dyadic at every such format.

For a local starting state, compare the exact intended RK increment (evaluated at 320 bits and checked against an Arb interval) with the certified true-flow increment. This is truncation error in component RMS. Evaluate the rounded-coefficient method at 320 bits and separately at format q: the first difference measures coefficient quantization, the second arithmetic error in the increment. Input rounding here is exactly zero. The total increment error compares the low-format step with the certified flow. Stored-state error also includes final addition. An independent arithmetic implementation evaluates the exact mathematical RHS at each actual dyadic stage state and time, then rounds it once to q (both interval endpoints must round identically by monotonicity of round-to-nearest-even; increase interval precision if necessary). All other Butcher operations remain at q. This is an oracle comparator, not an equal-cost algorithm. It tests dependence on RHS implementation rather than pretending roundoff is wholly intrinsic to a tableau.

For global endpoints use horizon 8H with 8 or 16 fixed steps from the first catalogue state. All intended and rounded-coefficient high-precision local increments and global endpoints are checked against independently evaluated exact-tableau or rounded-tableau interval maps, including all compositions in a trajectory. Largest interval discrepancy bound approximately 7.68×10⁻⁹⁴ locally, 1.45×10⁻⁸⁵ globally; minimum observed truncation/error-bound separation 8.98×10³³ and 5.08×10²⁹. These are reported approximate magnitudes of certified bounds, not a claim every printed floating statistic is itself exact. Unresolved near-zero channels would be excluded rather than counted as exact ties; none occurred.

## Predictors and held-out evidence

For each tree t, relative ("unscaled") defect is $t!\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1$; the conventional coefficient divides this defect by $t!\sigma(t)$. Compare conventional ℓ2 and relative ℓ2/max, and the chain term. For a contextual signed predictor, compute the formal RK and exact-flow Taylor coefficients directly with Arb series, without enumerating trees. Time is evaluated at each stage clock. The first two candidate grades beyond p produce the principal and two-grade signed error vectors (before RMS). The same recurrence through grade 3 on rounded tableaus gives a signed estimate of coefficient leakage; exact intended conditions hold through that grade. All 12,243 lower-grade components on the frozen states contain zero in the exact-tableau enclosures.

All rankings/ratio skills are no-fit comparisons at the same order, mechanism, state, step and (if appropriate) format, between different constructor families. Nest all formula/state/step/format pairs within each (mechanism, unordered family pair), then weight family pairs equally within mechanism and mechanisms equally. The magnitude skill is 1 minus the ratio of averaged squared errors in log2 error ratios to averaged squared actual log2 error ratios. It is not a population R²; negative means worse than predicting equal error. Rank concordance omits truth ties and assigns 1/2 to predicted ties. Grade-valued scores permit magnitude comparison only at equal grade; coverage is recorded separately.

Local truncation skill (larger is better):
| p | conventional ℓ2 | unscaled ℓ2 | unscaled max | signed principal | signed two-grade |
|---:|---:|---:|---:|---:|---:|
|4|.084|.112|.000|.992|.999993|
|5|.801|.846|.837|.981|.993800|
|6|.636|.631|.662|.971|.998738|
|7|.416|.318|.266|.450|.999556|
|8|.677|.580|.547|.998|.999902|
|9|−1.448|−1.373|−1.869|.555|.996899|
|10|.683|.365|.406|.849|.999505|
|12|−.975|−1.690|−2.069|−.077|.997589|

Two-grade rank concordance is .9722–1 with full coverage. The ordinary principal-only contraction can fail at orders 7,9,12 even in these short smooth steps because its leading vector is unusually small for some method/problem pairs. Both signs and the next grade matter. No single static normalization wins across orders: unscaled ℓ2 is better in this order-5 panel, conventional ℓ2 in orders 7,8,10. Order 9 has only one constructor pair, and order 12 has three, so their values are small-sample evidence, not global rankings.

Precision-specific leading coefficient-leakage grade/magnitude gets same-grade skill .8798–.9879 for orders 5–12 (coverage .714–1). Signed leakage through grade 3 gets .999953–.999999 across all eight orders, full coverage and rank ≥.99969. This is model-conditioned, not a universal scalar descriptor.

Static small-step arithmetic energy K0 and the Jacobian-conditioned Kcontext are the **same** heuristics as the earlier polynomial panel. K0 native-increment skill by order is .004,.172,.748,.873,.675,.872,.175,−.020; Kcontext .004,.182,.758,.883,.687,.889,.195,−.027. They distinguish severe cancellation cases, but not the ordinary close low/high-order methods reliably. Stored-output and global-endpoint arithmetic skills are much worse, often negative. Native versus exact-once-RHS increments differ in 67.7–85.5% of mechanism/format cases; their actual arithmetic orderings agree only .634–.883 across the orders with several families (order 9's single pair agrees exactly). Medians of native/oracle arithmetic norm ratios are usually near one; close medians do not imply identical rankings. This is direct evidence that the operation convention matters. The contextual score remains heuristic, and once-rounded oracle results are not a practical performance comparison.

At 53-bit precision the equal-mechanism proportions with arithmetic increment error exceeding truncation error are:
|p|4|5|6|7|8|9|10|12|
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
|proportion|0|.014|.118|.544|.651|.917|.897|.972|

At 113 bits this fraction is zero except .056 at order 12. These concern the selected state and step regimes. They are not error rates for all applications.

## Coverage, failure and reproducibility

- 1,872 intended local increments, 7,488 low-format local increments; all physical guards pass, all oracle RHS values resolve, and no coefficient or arithmetic-increment channel is unresolved at its interval floor.
- 416 intended global trajectories, 1,663 of 1,664 low-format global trajectories. One failure retained explicitly: TanYam7, FLRW base state, 11 bits, coarse step H. At the second stored output the density becomes −9/256 under native RHS and −15/256 with the exact-once oracle; high-precision intended and rounded-coefficient trajectories have positive minimum density .19384 and .02751 respectively. Do not treat the failed path as a sample of valid endpoint error.
- Twice independently ran the full final read-only comparison on identical pinned method data (first local packet, then published source); raw canonical JSON hashes and compact result hash are identical. The reference certificate and guard diagnostic were separately replayed. No coefficient condition is inferred from an approximate integration result.

Reproduce with `./reproduce.sh [research-directory]` (defaults to the parent). Versions pinned in environment.txt. The source method/analysis/census files are checked by INPUTS.sha256; no duplicate method tables. The script regenerates references, audits, raw observations and summary, then compares their canonical hashes and compact receipt. The generated raw observations may be omitted from version control, but the source, reference certificates, expected summary and audit receipts are sufficient to reproduce them. All data and code are mathematical numerical experiments only.

Result: the nonpolynomial extension strengthens the evidence for short signed series and for separating precision-specific coefficient leakage from execution-dependent arithmetic. It does not identify a unique universally best static RK accuracy norm, establish probability-representative coverage, or add arbitrary application counts for parameter/mesh variations.
