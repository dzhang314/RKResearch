# Near-order Runge–Kutta tableaux: coefficient storage, arithmetic and true-flow accuracy

**Main findings.** Making all order conditions through a proposed target smaller is not the same as improving actual ODE accuracy. In one previously constructed five-stage family, the next unmeasured grade actually diverges. In four confluent rational families, raw arithmetic and coefficient-storage errors have approximately two inverse powers of the coalescence parameter in a controlled regime. Using the same stored tableau but evaluating two cancelling pairs as differences removes one arithmetic pole; storing the exact intended pair sums as separate coordinates also removes one coefficient-storage pole. This is an implementation and representation change, not a new higher-order RK tableau.

No exact stage-count lower or upper bound is changed. The numerical comparisons are fixed-step local errors, not adaptive or equal-work solver rankings.

## 1. Five exact rational families and the distinction between order and target

The inputs are the previously established rational constructions:

| Family | Stages | Exact classical order | Approximate target \(p\) | First nonzero defect grade \(k\) | Rate through target |
|---|---:|---:|---:|---:|---|
| p5-exact4 | 5 | 4 | 5 | 5 | \(\Theta(\varepsilon^2)\) |
| p5-exact4-sharp | 5 | 4 | 5 | 5 | \(\Theta(\varepsilon^2)\) |
| p5-relaxed | 5 | **2** | 5 | **3** | \(\Theta(\varepsilon^2)\) |
| p6-exact5 | 6 | 5 | 6 | 6 | \(\varepsilon\) |
| p5-H | 5 | 4 | 5 | 5 | \(\Theta(\varepsilon^2)\) |

The second is the rational near-root witness in the exact-order-four sharp-constant packet, not an assertion that a decimal approximation to an algebraic root attains the exact optimum. The final family retains all twelve exact H identities, with a rational clock obtained by certified-sign bisection of the prior polynomial numerator; the square moment need not hold exactly on these rational approximants. All declared orders and retained conditions are directly rechecked on the entire grid, with rational tree recursion. The relative residual convention is

\[
 r_t\coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1,\qquad
 \delta\coloneqq\max_{|t|\le p}|r_t|,\qquad
 M\coloneqq\max(1,\max_{i,j}|a_{ij}|,\max_i|b_i|).
\tag{1}
\]

Every member of these families has lower exact order than the target. Its leading truncation term is not in general of order \(p+1\). In particular the smaller unrestricted p5 residual constant does not compensate for a grade-three defect at small step sizes.

The frozen grid is \(\varepsilon=a2^{-j}\), with \(a\in\{1,3/5\}\) and \(j=4,6,\ldots,44\). There are 42 tableaux per family and seven ordinary controls: classical and three-eighths RK4, Butcher 5, Cash–Karp 5, Dormand–Prince 5, Butcher 6, and Verner 65 (6). Exact tables and source hashes are archived. The complete intended and rounded relative residual vectors through \(p+2\) have exact hashes in the algebra inventory, together with exact first-two-grade values, conventional symmetry-normalized magnitudes, and coefficient-storage leakage separately. The actual format-specific order is not inferred from a small residual.

## 2. Exact finite-step obstruction in the older H family

The H family has \(R(z)=\sum_{j=0}^5 z^j/j!\) identically, but its nonlinear weights above grade five need not remain bounded. Write \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and \(\mathbf d=A\mathbf c=(0,0,D,E,F)^T\). The clocks are \((0,u,v,1,w)\), with \(w=1+\lambda\varepsilon^2\), \(\lambda=1/4\). In the chosen branch \(u\to(6+\sqrt6)/10\), \(v\to v_0=(6-\sqrt6)/10\). The earlier reconstruction gives

\[
 b_5\sim-\frac1{6\lambda\varepsilon},\qquad
 E,F\sim\frac{E_0}{\varepsilon},\qquad
 E_0\coloneqq\frac{3-5v_0}{20(1-v_0)}\ne0 .
\tag{2}
\]

The square moment \(\mathbf b^T\mathbf d^{\odot2}\) is bounded: in the rational root bracket of width \(\varepsilon^6\) the numerator of its residual is \(O(\varepsilon^6)\) and the reconstruction denominator is \(\Theta(\varepsilon^2)\). On the other hand,

\[
 \mathbf b^T\! C\mathbf d^{\odot2}-\mathbf b^T\mathbf d^{\odot2}
 =b_3(v-1)D^2+(w-1)b_5F^2
 \sim-\frac{E_0^2}{6\varepsilon}.
\tag{3}
\]

The left-hand first weight belongs to the six-vertex tree with two two-vertex chain children and one leaf child. Its factorial is 24. Consequently its normalized residual times \(\varepsilon\) tends to the exact nonzero constant

\[
 -4E_0^2=-\frac{33}{100}+\frac{3\sqrt6}{25}.
\tag{4}
\]

This is an actual obstruction to finite-step convergence as the order-five residual is minimized. In the elementary-differential-isolating polynomial test system, with one variable per tree vertex, zero initial values, and each derivative the product of its child variables, the root output of an RK step is exactly the elementary weight times \(h^6\). Its error diverges at any fixed nonzero \(h\) along this sequence. No uncontrolled higher-order expansion is used for that conclusion.

## 3. Confluent families, internal polynomials and operation transfer

The other four families are different. Exact Laurent certificates in `symbolic.json` verify the following statements for all four in the rational function field. The first two stages have clocks 0 and \(\varepsilon\). Every coefficient has at most a simple pole. The sum of the first two coefficients in each subsequent row is analytic at zero, as are all remaining coefficients. The last two rows, after padding the penultimate row by zero, have bounded first-two entry differences whose sum is \(O(\varepsilon)\); all other entry differences are \(O(\varepsilon)\). The last two weights have bounded sum. The first two output weights also have bounded sum (the near-sharp family has opposing poles in these early weights; the other three have bounded early weights); the middle weights are bounded.

These valuations prove boundedness of **all fixed-degree tree weights**, not merely the tested grades. Induct on the tree: the first two weight vector components differ by \(O(\varepsilon)\), the later row action uses a bounded pair sum and a simple pole times that first-component difference, and the last two components of each row action differ by \(O(\varepsilon)\). Entrywise products preserve boundedness and the last-component difference estimate. The final weighted evaluation uses the two coalescing output pairs. The same argument at actual polynomial stages removes every pole in \(\varepsilon\) of the real one-step map and gives an analytic limit at zero. This limit is not a finite ordinary tableau of target order. It gives, uniformly on a sufficiently small compact polynomial IVP neighborhood,

\[
 \|y_{\rm exact\ tableau}-y_{\rm flow}\|
 \le C(\varepsilon^r h^k+h^{p+1}),
\tag{5}
\]

where \(r=2\) for the p5 families, \(r=1\) for p6, and \(k\) is the first defect grade from the table. The bounded higher-grade tail is essential. Equation (5) does **not** apply to the H branch.

The scalar internal polynomials of the direct Butcher implementation are

\[
 \mathbf P(z)\coloneqq(I-zA)^{-1}\mathbf1,qquad
 \mathbf W(z)^T\coloneqq\mathbf b^T(I-zA)^{-1},\qquad
 H\coloneqq\max(1,\max_i\|P_i\|_{\rm coeff},\max_i\|W_i\|_{\rm coeff}).
\tag{6}
\]

Here the polynomial coefficient norm is the largest absolute coefficient; the stage-value perturbation polynomials are \(Q_i(z)=zW_i(z)\). Exact Laurent checks show \(P_i\) bounded and \(H=\Theta(\varepsilon^{-1})\), as is \(M\), in the four confluent families. **H is not M**: for p6-exact5, \(M\sim5/\varepsilon\), whereas \(H\sim1/(180\varepsilon)\). In the H branch the forward stage polynomials themselves diverge. The ordinary stability polynomial is insufficient in both cases.

A primitive row multiplication error is not a unit stage perturbation: its magnitude scales with the cancelling intermediate product. On the scalar reference equation \(y'=-y\) at \(z=-h\), the output transfer polynomials for a row product include \(zW_i(z)a_{ij}P_j(z)\) after dividing the increment perturbation by \(z\). A tail row has \(b_s a_{s2}=\Theta(\varepsilon^{-2})\), so the unmasked coefficient norm of these transfer polynomials is \(\Theta(\varepsilon^{-2})\). Stage additive errors instead use \(W_iP_i\); output product and partial sum errors use \(b_iP_i\) and the weighted prefixes. The scalar operation RMS diagnostic \(K(-h)\) adds the squared transfer magnitudes of these primitive errors, masks exact power-of-two multiplications and zero copies, multiplies by 1/6 for the relative-phase model, and divides the resulting square root by \(|\sum_i b_iP_i(-h)|\). It uses a fixed operation tape and a standard scalar test, not a deterministic bound or a universal problem-independent ranking.

The exact raw relative condition sensitivities of the grade-one and grade-two order equations (the second for A alone) are \(\sum_i|b_i|\) and \(2\sum_{i,j}|b_i a_{ij}|\). They have pole orders one and two. The exact leading constants for p5-exact4 are 2 and 8, and for p6-exact5 are 1/90 and 2/9. The simpler second coefficient sensitivity and the full scalar energy have the **same exponent** in the double-amplification regime below.

## 4. A mathematically equivalent, less singular arithmetic representation

At every row with at least two entries use the identity

\[
 a_{i1}\mathbf k_1+a_{i2}\mathbf k_2
 =(a_{i1}+a_{i2})\mathbf k_1+a_{i2}(\mathbf k_2-\mathbf k_1),
\tag{7}
\]

where the slope difference is computed identically for every row. Use the corresponding identity for the last two output weights.

There are three different tests:

1. **Raw:** store each coefficient independently, evaluate the direct sums.
2. **Same stored map:** regroup already-rounded coefficients by (7). Its exact mathematical RK map is identical to that of (1); forming the grouped sums is part of arithmetic.
3. **Grouped intended storage:** store the exact intended sum and second coefficient independently, then round these *representation coordinates*. The effective stored first coefficient is the exact dyadic difference of those two stored numbers. The stored RK map need not equal that of (1), even though their intended real maps are the same. This distinguishes quantization from evaluation.

In representation (3), only bounded row sums (not the large difference multipliers) contribute to the row-sum derivative in the grade-two condition. The grade-two relative A sensitivity becomes \(\Theta(\varepsilon^{-1})\), not \(\Theta(\varepsilon^{-2})\), with leading constants 26 and 293/225 for p5-exact4 and p6-exact5. The output-weight contribution to that grade-two sensitivity remains bounded. The near-sharp family's early weights still give a simple grade-one sensitivity pole with the **last-pair-only** output grouping tested here. Grouping both early and late output pairs would bound grade-one sensitivity for that family too; that additional code variant was not tested.

There is a useful uniform estimate underlying this change. Assume normal arithmetic, no overflow/underflow, a fixed compact state neighborhood with bounded first and second derivatives of the RHS, small fixed maximum h, and relative coefficient/operation errors of scale u with \(u/\varepsilon\) sufficiently small. For the raw sums, cancellation of large first-two coefficients is perturbed by \(O(u/\varepsilon)\); stage-state errors are bounded by \(C u(1+h/\varepsilon)\). The large output weights give the worst-case increment estimate

\[
 C(hu/\varepsilon+h^2u/\varepsilon^2).
\tag{8}
\]

The two terms also occur as actual independent coefficient sensitivities on the scalar test; for the double term use the nonzero pole of \(b_s a_{s2}\). This is a worst-case scale, not an assertion that deterministic RNE saturates it.

For grouped intended storage, every row uses the same computed early slope difference, of size \(O(\varepsilon h+u)=O(\varepsilon)\). Hence its large difference product is bounded. An individual later stage can still have error \(O(u/\varepsilon)\). The *difference* of the final two stage rows nevertheless has error \(O(u)\): the coefficients of each regular shared slope differ by \(O(\varepsilon)\), multiplying its \(O(u/\varepsilon)\) error, and the large difference multipliers differ by \(O(1)\), with independent storage errors \(O(u/\varepsilon)\) multiplying the common \(O(\varepsilon)\) difference. Regular-coordinate storage and bounded-product rounding add only \(O(u)\). The stage-state update preserves an \(O(u)\) difference error. For the RHS, bounded Jacobian and Hessian give an error of the final slope difference bounded by a constant times the stage-difference error plus \(\varepsilon\) times the individual stage error, again \(O(u)\). The final grouped divided difference amplifies this once, so the total increment estimate becomes \(C hu/\varepsilon\). Any remaining ungrouped opposing early weights have only this one-pole error as well. Add a final \(O(u)\) state storage error if the rounded state, rather than the increment, is the observable.

This argument depends on the coherent shared earlier slopes and on storing the regularized intended coefficients. Merely reordering the original independently rounded coefficients cannot retroactively change their exact stored map. The actual experiment separates these cases.

Balancing (5) and (8), omitting constants and the higher-order tail, suggests the two nominal raw regimes

\[
 \varepsilon\asymp(u h^{1-k})^{1/(r+1)}\quad(\varepsilon\gg h),
 \qquad
 \varepsilon\asymp(u h^{2-k})^{1/(r+2)}\quad(\varepsilon\ll h).
\tag{9}
\]

The transition is \(u\asymp h^{r+k}\). Grouped intended storage has the first scale in this bound. The actual optimizer can depart greatly from (9) because of coefficient phases, signed cancellations, and the higher-grade tail. In particular a true error plateau need not justify using the most singular tableau.

## 5. Frozen true-flow numerical comparison

Ten reused benign autonomous polynomial mechanisms: six discovery models (thermostat, circuit, Rosenbrock gradient, resource competition, affine oscillator moments, three-wave envelopes) and four heldout formulations (coupled elastic modes, periodic Allen–Cahn, Cattaneo thermal flux, primal-dual constraint flow). Source links and equation expressions are in the model manifest. These are not new census counts. Some broad domains occur in both splits; entire individual heldout equations are nevertheless untouched in the selection.

Use eight fixed small dyadic starting vectors per model, exactly representable even at 11 significand bits; split into disjoint halves of four. The same states are used at all precisions so that differences cannot be attributed to rounding the starting point. The three h values are the previous model base divided by 2, 16 and 128. Use MPFR nearest-even at 11,16,24,32,53,80,113 significand bits with its broad exponent range, not a claim of native IEEE16/32/64/128 behavior. Indeed, 29/30/30/30/32 of the 42 raw grid points (H/exact4/sharp/relaxed/exact5) already exceed binary16's finite coefficient range at q=11; other intermediate underflow/overflow constraints were not tested.

The exact-flow reference is the endpoint of a high-precision Taylor polynomial, certified by exact rational residual and Lipschitz tube estimates. There are 240 such endpoints, independent of method and precision. Maximum certified infinity radius 1.20e-53, with a distinct Taylor degree/precision replay. Normalize the four errors (ideal exact-tableau truncation, stored-tableau minus ideal, actual arithmetic minus mathematical stored map, and total) by the norm of the true-flow increment or final state, separately. Their **signed vectors** sum before RMS is taken. No quadrature-addition identity or interpretation of all error as truncation is assumed.

There are 1,070,160 actual finite-precision step records, including both grouping diagnostics and ordinary controls. All complete. The 5,340 selected 320/448-bit comparisons of mathematical maps agree to relative 1.02e-66; the reference uncertainty is at most 5.62e-46 of any actual total local RMS, including all grouping variants. Every signed decomposition is checked.

### Pole exponents in actual arithmetic

Restrict before looking at errors to \(\varepsilon\le h/16\), \(q-2\log_2(1/\varepsilon)\ge12\), and require four epsilon values per line. Each line fixes equation, h, q and epsilon multiplier. There are 156 lines per confluent family. The following are median slopes of log2 relative increment RMS divided by unit roundoff, against log2(1/epsilon):

| Family | Raw arithmetic | Same-map grouped arithmetic | Grouped-intended arithmetic | Raw coefficient error | Grouped-intended coefficient error |
|---|---:|---:|---:|---:|---:|
| p5-exact4 | 2.004 | .999 | 1.001 | 2.022 | .955 |
| p5-exact4-sharp | 2.001 | .999 | 1.002 | 1.986 | 1.016 |
| p5-relaxed | 1.995 | 1.000 | 1.000 | 1.984 | .945 |
| p6-exact5 | 2.001 | 1.000 | .999 | 1.938 | 1.017 |

Thus the grouping reduces the arithmetic exponent even with the **same stored map**, but only grouped intended storage reduces the storage exponent. The scalar operation-weighted prediction achieves adjacent log-ratio skills .987/.988/.988/.968 for raw arithmetic (relative to the equal-error baseline); simple H gives .740/.740/.743/.728. In the grouped tape both H and the new tape's scalar energy have slope one and nearly equal skill .965–.971. These are within-line adjacent comparisons, averaged by line, not a claim of population variance explained. They demonstrate the missing product scale, not grounds to create an independent new accuracy coordinate measuring another symptom of the same cancellation mechanism.

A separate broader precliff comparison over all sizes with \(q-2\log_2(1/\varepsilon)\ge12\) gives median same-stored grouping gains in arithmetic increment RMS of about 2^8 for the p5 families and 2^10 for p6; grouped intended storage reduces median storage RMS by about 2^15. These wide-range medians are descriptive of this parameter grid, not guaranteed gains for a near-optimal practical method.

### Finite-step tails and exact order matter

On the nonlinear coupled-modal beam at its coarse h the H family's ideal relative increment error goes from approximately 2^-26 at epsilon=2^-4 to 2^49 at epsilon=2^-44. On the affine oscillator moment system its exact ideal error is constant across the same range, because R is constant. The coalescent exact4 family instead has a bounded tail. At epsilon=1/16 the relaxed family's ideal error relative to the exact4 family has median factors about 2^4.88, 2^13.90, 2^23.15 as the step decreases, despite the smaller target residual. This is why a uniform norm through the target grade loses essential information.

### Choosing epsilon: actual heldout accuracy and finite-grid Pareto fronts

For each family/format/step/policy, select one common epsilon on discovery by the domain-balanced mean log RMS (equal domain weight, then equal model weight within it). Evaluate that exact choice on the four heldout formulations. Regret is heldout geometric-mean RMS divided by the best geometric-mean RMS on the same finite grid for that policy. This is not optimization of a continuous real epsilon. Report both the increment and stored-state channels, fronts of (stored factorial residual, heldout error), and fronts of (intended coefficient cap, heldout error). The actual optimum often lies at an endpoint or on a very shallow higher-grade error plateau.

Three fixed no-fit choices are recorded: smallest actual-format residual through target; the bound-balancing model (9) with unit constants and no higher tail; and a grade-aware reference proxy. The last uses the largest conventional B-series coefficient magnitude (including the actual storage change) at each grade through p+2, multiplied by the corresponding h power for an increment-relative error, in quadrature with the scalar energy times u. It assumes unit derivative scale and a scalar reference problem, so it is not a problem-independent universal norm. No observed accuracy coefficient was fitted.

For raw arithmetic, the median/90th percentile heldout regret factors over the seven q and three h design strata are:

| Family | Residual-only format choice | Grade-aware proxy | Discovery-selected actual error |
|---|---:|---:|---:|
| p5-H | 9.46 / 9.71e7 | 1.00 / 1.00 | 1.00 / 1.00 |
| p5-exact4 | 1.27 / 119.5 | 1.00 / 1.10 | 1.00 / 1.11 |
| p5-exact4-sharp | 1.53 / 126.7 | 1.00 / 1.42 | 1.00 / 1.23 |
| p5-relaxed | 1.30 / 46.8 | 1.00 / 1.21 | 1.00 / 1.59 |
| p6-exact5 | 147 / 1.05e8 | 1.015 / 1.36 | 1.001 / 2.32 |

On the grouped-intended p6 panel the corresponding grade-aware regret is 1.036/1.356, versus 13.4/779,640 for minimizing actual-format residual alone. Independent crossed state halves of four in discovery and heldout give discovery-choice 90th regrets (raw p5 exact4/sharp/relaxed/p6) 1.37/1.25/1.53/2.63. This is evidence for retaining grade and arithmetic information, not for an extra intrinsic scalar that combines them. The models, families and parametric variants are not independent population samples.

One-step comparisons against ordinary controls also use discovery selection and the same heldout formulations. For the p5 exact4 raw family at q=53/coarse h, the selected epsilon has about 126-fold smaller heldout increment RMS than the selected four-stage exact order-four control, but about 9.4-fold larger error than the selected exact-order-five control. At the smallest h it is worse even than the order-four control because arithmetic dominates. Across all 21 q/h strata, raw p5 exact4 beats the lower-order controls in 38.1% and the exact higher-order controls in none. Raw p6-exact5 beats the exact-five controls in 52.4% and exact-six controls in 14.3%; grouped intended in 57.1% and 23.8%. The latter wins include low-precision regimes where the errors of ordinary methods are also dominated by roundoff. They do not establish an exact order-six method in six stages, a fixed-work advantage, an optimal integrator, or a universal ranking.

## 6. Replay and research recommendation

The packet contains complete exact frozen inputs, algebraic residual/conditioning profiles, exact rational reference endpoints and radii, exact Laurent valuation certificates, aggregate results and selected full parameter curves. No duplicate 30-block raw cache is committed. Its hashes and a fresh reproducible script are supplied; the complete blocks can be regenerated with MPFR, Python, NumPy and SymPy. The earlier published source files are identified by hash; the frozen replay does not require rebuilding or reading the rest of the repository.

- `families.py`, `prepare.py`: exact reconstructed tableaus and frozen inputs.
- `symbolic.py`: exact Laurent checks supporting the confluent-map and conditioning conclusions.
- `algebra.py`, `scalar_grouped.py`: exact stored and intended order profiles; prescribed scalar operation transfer.
- `truth.py`, `rkstep.py`, `run.py`: certified references and actual arithmetic under three precise conventions.
- `analyze.py`, `extras.py`: selection, heldout validation, exponent and Pareto comparisons; representative full sweep curves.
- `reproduce.sh`, `EXPECTED.json`: fresh replay and artifact checksums. Use gmpy2 2.3.2/MPFR 4.2.2, NumPy and SymPy 1.14.0; alternative versions may change bytes of numerical summary fields.

**Recommendation:** do not promote a new intrinsic score. Keep exact order, grade-resolved signed truncation, actual format-specific coefficient leakage and implementation-conditioned arithmetic distinct. The raw maximum residual, coefficient cap and internal polynomials alone cannot rank these near-order methods; a mathematically equivalent grouped representation can profoundly alter actual precision behavior. The next important general accuracy question is whether an intrinsic principal-residual measure predicts error at equal work under genuine adaptive embedded pairs once the reliability, bias, and conditioning of the error estimator and the step-size controller are separated. This remains different from the fixed-local-step results here.
