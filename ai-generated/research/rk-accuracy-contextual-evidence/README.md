# What the accuracy benchmarks establish

**Conclusion.** The small intrinsic/reference-test scorecard has stabilized. Keep the exact principal signed rooted-tree defects (summarized by the maximum unscaled discrepancy), the separate linear defect, actual format-specific coefficient leakage, and a declared direct-Butcher arithmetic test/conditioning diagnostic. The four agreed absolute-stability geometry measures describe the intended method. More static unsigned numbers are unlikely to solve the remaining problem: actual cumulative numerical error depends on signed directions, propagation, coefficient rounding, implementation, and the requested observable.

This report organizes the contextual evidence, not a new experiment or a new weighted score. The companion intrinsic-scorecard study supplies the held-domain/held-constructor statistical comparisons. The evidence ledger identifies the sealed primary packets and nested replays. The underlying canonical receipts govern all numerical claims; this is a compact evidence synthesis, not new independent validation. Counts are **execution or comparison counts**, not independent observations of a population. The latest verified structural census is **273 conservative equation signatures**, not 273 statistically independent workloads or a fully crossed benchmark.

## 1. Distinguish the targets before comparing accuracy

For the same initial value, exact step schedule and intended branch, distinguish

* \(y_*(T)\): trajectory of the intended exact tableau;
* \(y_q(T)\): trajectory of the exactly evaluated tableau whose coefficients were rounded to precision \(q\);
* \(x(T)\): actual finite-arithmetic implementation;
* \(\varphi(T)\): true ODE flow.

Then the signed identity is
\[
x-\varphi=(y_*-\varphi)+(y_q-y_*)+(x-y_q).
\]
The terms are truncation, coefficient conversion and arithmetic. They are vectors, not nonnegative magnitudes. Input and grid conversion are additional channels if those inputs differ. Implicit stage-solving and output expression errors can be separated at each step. Selecting the wrong algebraic stage branch is a separate error, not merely a large arithmetic residual.

Do not conflate the cumulative **separately advanced stored-map** difference \(x-y_q\) with a **true-flow pathwise contribution**:
\[
\sum_k [\varphi_{T,t_{k+1}}(x_{k+1})
             -\varphi_{T,t_{k+1}}(\Psi_q(x_k))].
\]
The latter evaluates defect contributions along the actual native path, then transports them by the true flow. Together with the corresponding other channels it gives an exact telescope, but an individual channel is not the difference of two separately marched numerical trajectories. Even in the matched monotone study, these two arithmetic targets differ in 16 of 1,152 strict rankings and their norm ratio reaches roughly 10.2.

### Why no universal static error rank

The principal local error is a signed B-series contraction, not the norm of the coefficient vector itself. The independently audited simultaneous-contraction theorem realizes arbitrary linear combinations of principal defects as one actual state error in a triangular polynomial ODE. Universal principal-grade dominance of residual vector \(r\) over \(s\) is therefore equivalent to \(r=\lambda s\) with \(|\lambda|\le1\). This is not finite-step dominance. The separate global-propagation impossibility theorem is stronger: even complete exact-start local defects, the exact trajectory and all elementary differentials along it do not bound general finite cumulative error without off-trajectory propagation information.

These exact results explain why an intrinsic descriptor can screen and compress methods but cannot universally predict their actual accuracy. Problem-side derivatives and error geometry genuinely contain information absent from the tableau.

## 2. Where contextual information helps

The numerical experiments below reuse exact method inventories and pre-existing model mechanisms where stated. A relative-error threshold compares the norm of the **signed predictor minus the specified target** with that target's norm. Certified thresholds and strict ranks use outward intervals; medians and ratios are descriptive midpoint displays. Extra working bits are relative to each native MPFR precision. None is an equal-cost assertion.

| Question | Strongest completed controlled evidence | Interpretation |
|---|---|---|
| Are principal defects sufficient for local truncation? | [On the three new geometry/thermal mechanisms](../erk-accuracy-geometry-thermal-holdout), all 51 unique method designs, the signed first-two-grade contraction has no-fit log-ratio skill .979–.99998 across the tested orders; some static norms and even principal-only contractions have negative skill at orders 9/12. | Correct leading directions and sometimes another grade matter. This is local and problem-conditioned, not another static column. |
| Does adding formal grades fix stiff finite steps? | [Same 144 high-precision rotating trajectories](../rk-accuracy-rotating-signed-stage-defect): signed principal/2-grade/3-grade equal-order ranks 35/48, 32/48, 33/48; a stage-defect resolvent 42/48, one Newton nonlinear correction 46/48. The oracle local signed defect with derivative transport gets 48/48. | Ordinary asymptotic expansion can be poor outside the asymptotic regime. The stage-defect comparison uses ideal local stages and an extra block solve, not a cheap general estimator. |
| Does local direction survive global propagation? | [In 1,152 matched rotating implicit trajectories](../rk-accuracy-rotating-monotone-global) (11,520 steps), transported actual signed defects predict 1,115/1,116 strict total ranks, versus unsigned local sum 916/1,116 and scalar attenuation 918/1,116. Nonlinear total linearization discrepancy has median .000331 but maximum .944. | Signed transport explains much of the controlled endpoint behavior but can fail for nonlinear cancellation. Includes cross-order matched blocks; use separately reported equal-order subsets where relevant. |
| Is a residual norm sufficient for actual implicit arithmetic? | [On first steps of that same rotating cohort](../rk-accuracy-implicit-residual-predictor): scalar residual norm 220/384 equal-order ranks; one signed residual/Jacobian correction at q+16 yields all 384 and all 1,152 output relative discrepancies certified ≤1%. Native-q correction only 10/1,152 within 1%. | Accurate residual evaluation and direction/conversion matter; a small residual norm alone is not output error. |
| Can cumulative arithmetic be predicted without an exact-flow derivative? | Same 1,152 rotating paths, now against independently advanced exact stored trajectories: the [fused q+16 one-RHS stored-tangent predictor](../rk-accuracy-stored-tangent-propagation) gets all 384 equal-order and all 1,152 matched ranks, 1,119 paths within 1%, all within 10%; [posterior certificate](../rk-accuracy-stored-posterior-certificate) covers all 11,520 steps and resolves every rank. | The fused predictor requires actual stages and an additional solve, but no exact-flow oracle. Posterior interval certification needs additional inverse columns and high-precision intervals. |
| Does exact nonlinear propagation improve ERK arithmetic estimation? | [Previously counted 18 polynomial formulations](../erk-accuracy-nonlinear-difference): 1,632 paths, paired q+16 all 544 same-order ranks and all ≤1%; linearized 543 ranks, 1,626 thresholds. [Previously counted 12 primary analytic formulations](../erk-accuracy-analytic-difference): 1,152 paths, 384/384 ranks and all ≤1%. | Causal finite differences are not limited to linearizations or polynomial fields. Practical same-q residual evaluation is much weaker. Direct higher-precision rerun remains a strong comparison, with no runtime comparison. |
| Can small coefficient leakage be separated from larger arithmetic error? | [Triad propagation](../erk-accuracy-triad-channels) on 14 previously counted formulations, 1,296 paths: q+16 all coefficient discrepancies ≤1%, median \(2.80\,10^{-14}\), strict 1,240 wins/55 losses/1 unresolved versus subtracting arithmetic from total; all 1,296 wins versus separately rerunning in q+16. | Stable direct small-channel propagation avoids cancellation. This is exact intended-versus-stored attribution, not true-flow truncation or a new intrinsic score. |

These are distinct estimands, not seven unrelated benchmark populations. In particular the rotating studies repeatedly use the same 1,152 native trajectories (or their specified 144-path subset). The explicit polynomial, analytic and triad comparisons reuse existing formulations and table families, with different evaluated expression tapes where disclosed. Do not sum their path counts and call the sum independent validation.

### An example of the direct nonlinear correction

For explicit RK, let \(U_i\) be the native recorded stage, \(r_i\) its exact stored-equation residual, \(e=x-y_q\), and \(d_i=U_i-Y_{q,i}\). Causality gives
\[
d_i=e+r_i+h\sum_{j<i}a_{q,ij}\,\delta f_j ,
\qquad
e^+=e+r_{\rm out}+h\sum_j b_{q,j}\,\delta f_j,
\]
where \(\delta f_j\) compares the actual stage and its corrected state/time, with actual rounded clock differences retained. The two-field difference \(d(PQ)=P\,dQ+Q\,dP-dP\,dQ\) and guarded analytic analogues avoid subtracting two separately rounded order-one values. For the triad, apply these differences on both native-to-stored and stored-to-intended channels; include the exact coefficient deltas in the latter.

On a fixed bounded guarded grid, coefficient perturbation \(O(u)\), and working precision \(u_r\), direct stable coefficient propagation has absolute evaluation error \(O(u u_r+\omega)\) (intended-coefficient interval width \(\omega\)) versus a potential \(O(u_r)\) from separate subtraction. A coefficient-only diagnostic based on the native rather than corrected stored path incurs \(O(u^2)\), sharp in the exact duplicate-stage Euler calibration. These require a bounded smooth field, guarded primitives, no clipping, and nonvanishing target for relative accuracy. The experiment found arithmetic larger on 1,227/1,296 paths, coefficient larger on 69; their dot signs divide 648/648. The combined norm is smaller than either channel alone on 18 paths. Unsigned RSS gets 365/432 strict total arithmetic-plus-coefficient ranks; signed certificate gets 432/432, practical q+16 triad 414/432 (near ties remain). This is a reason to keep separate **signed** channels, not to fit another unsigned benchmark index.

## 3. Accuracy of implicit stage solves: exact conditional criteria versus practical performance

[Equivalent exact mathematical outputs](../rk-implicit-stage-residual-minimax) can behave differently when the stage equations are not solved exactly. For invertible \(A\), write \(\ell^\top=b^\top A^{-1}\) and stage-value residual \(r=\widehat Y-y\mathbf1-hAf(\widehat Y)\). The weighted-slope and stage-reconstructed outputs differ **exactly** by \(\ell^\top r\). In the scalar test equation, the residual transfer of the weighted formula is \(Q(z)=z b^\top(I-zA)^{-1}\); the reconstructed formula has \(Q(z)+\ell^\top\). Weighted output suppresses small-step residuals; reconstruction suppresses stiff-limit residuals. [An explicit exact first stage](../rk-explicit-first-stage-residual-minimax) can be eliminated with the same identity on the active implicit block.

For positive weights \(B=\operatorname{diag}(b)\) and \(BA+A^\top B\succeq0\), the negative-real minimax over constant residual corrections is exactly
\[
\mathcal R=\min_\mu\sup_{x\ge0}
   \|Q(-x)+\mu^\top\|_{B^{-1}}
   =\tfrac12\|\ell^\top\|_{B^{-1}}.
\]
This is a clean supplementary reference-test score **for the specified stage-value residual and norm**, minimized by the midpoint output. It is not a universal solver/roundoff score. For positive-weight algebraically stable L-stable methods of exact even order \(2N\), its [sharp tradeoff](../rk-lstable-residual-principal-pareto) with the maximum unscaled principal defect bounded by \(d>0\) is
\[
\min_{\delta\le d}\mathcal R
=\tfrac12\sqrt{N^2+(2N+1)/(1+\binom{2N}{N}d)}.
\]
Here \(A\) is invertible, stages unrestricted, and equality has \(N+1\) stages. For the stiffly accurate nonnegative-clock subclass, replace the quantity under the square root by its maximum with \(N(N+1)\). Odd-order Radau IIA attains \(N/2\) for order \(2N-1\). These are exact theorems with constructive arithmetic replays, not practical optimization over all solvers.

The chosen residual class must remain explicit. [A common dissipative (possibly nonnormal) linear generator](../rk-implicit-monotone-residual-convex-hull) has the exact complex-left-half-plane row-envelope bound; stable eigenvalues alone do not suffice. For independently varying scalar monotone stage derivatives, the exact minimax is the smallest enclosing ball of the principal-subset reconstruction rows. For noncommuting monotone vector stages, the [exact Gram SDP](../rk-implicit-vector-monotone-residual-sdp) is finite precisely under strict diagonal stability (positive weights, \(B\)-accretive \(A\), prescribed residual norm; sharp for distinct clocks). Gauss and right Radau pass; the constructed all-even-order Lobatto-node transition has infinite vector-monotone response despite its finite scalar optimum. These are complementary problem classes, not four estimates of one quantity.

Actual numerical evidence confirms the distinction.

* [Linear native solver panel](../rk-accuracy-implicit-native-stage-solve): 3,416 configurations and 11,224 output programs. Stage reconstruction versus slopes has median exact stage-solve error ratio 24.64 in small scalar relaxation, \(3.32\,10^{-5}\) in stiff scalar relaxation. Yet true-flow total is 1,486 better/504 tied/1,425 worse/1 unresolved. The exact minimax may favor the midpoint over reconstruction without the midpoint winning realized residual directions.
* [Nonlinear scalar panel](../rk-accuracy-implicit-nonlinear-stage-solve): 3,360 stage-policy solves and 10,080 output programs. In 318 tight Newton stage solves the native residual test reports success although the exact **conditional attainable floor** exceeds the declared exact tolerance. Tighter Newton improves stored-map execution substantially, but tight reconstruction versus weighted total is 361 better/410 tied/349 worse. A raw residual tolerance is not an exact forward-error guarantee.
* [High-order sharp frontier panel](../rk-accuracy-lstable-frontier-native): 6,960 native maps, 1,740 intended maps. At exact order 12 the extreme exterior member reduces scalar radius 3.24037→3.000007, but \(\max|A_{ij}|\) reaches \(1.91\,10^{27}\) and minimum weight \(7.57\,10^{-54}\). Relative to the same-order Lobatto transition, across all selected orders, scales and formats of the exterior-65536 parameter branch the median actual residual, total and truncation ratios are 22.969, 6.629 and 17.236. A smaller worst-case response to a **unit** residual says nothing about the size of the actual residual a solver generates.

Finally, even a zero exact residual and nonsingular local Jacobian do not prove the intended branch. [The midpoint finite-jet obstruction](../rk-implicit-branch-selection-obstruction) has identical arbitrarily many local derivatives at the supplied regular stage, but arbitrarily different intended-branch outputs. The correct certificate needs global uniqueness or an anchored validated continuation to the intended root. The posterior rotating certificate has a strong monotonicity uniqueness guard; do not transfer its conclusion to arbitrary multiroot systems.

## 4. Structural breadth and observable choice

The latest source-traced holdout contributes three genuinely different mechanisms to the existing conservative census, 270→273: gradient-dependent image diffusion, a probability-density Hamiltonian graph with density-dependent mobility, and coupled nonisothermal phase evolution. A conservative front-fixed Stefan finite-volume alternative is a **related** discretization and contributes zero additional mechanism count. The finite signature test checks declared state permutations and diagonal state/time rescalings; it is not a universal nonlinear coordinate equivalence classifier. States, parameter sweeps, clocks, meshes, precision levels, charts, replicated method labels and manufactured calibrations are nested diagnostics rather than new independent mechanisms.

That holdout retains 52 literal formula execution checks but classical RK4 and QD4 are exactly identical, leaving **51 unique tableau designs** in comparisons. There are 1,872 intended local and 416 intended global maps across all four literal formulations, 7,486 completed local format records (two native final-output branch failures on the related Stefan control), and 1,664 completed global format records. No primary-mechanism failures. The two low-precision guard failures are arithmetic-induced, not exact stored-map failures.

Coordinate/state norm and observed output are distinct. The new Hamiltonian graph has state-versus-Hamiltonian local ranking agreement only 3/9 for equal-stability-polynomial RK4/3/8. An independently certified order-eight pair reverses the preference: roughly 11.9 times better state RMS but 8.28 times worse Hamiltonian error. Neither an observable drift nor a rescaled coordinate norm can serve as universal state accuracy. Other already counted chart, invariant, singular-start, stiff and event studies should be retained as separate nested stress tests, not added to the census anew.

## 5. Recommended use and remaining gap

* **For comparing exact tableaux:** report order/stages, the signed principal vector and unscaled maximum, linear order/first chain defect, and intended scalar stability geometry. Keep conventional coefficients and worst-case conditioning available for diagnosis.
* **For a precision-specific tableau:** report actual rounded-coefficient defects and their first failed grade; retain several grades when small or cancelling. The stored polynomial can lose intended stability margins. These are conditional on the stored representation, not fixed mathematical-tableau values.
* **For an actual solve:** when accuracy matters, propagate the signed channels in the declared arithmetic implementation and norm, with the appropriate stored-map or true-flow target. For stiff problems, use residual transfer/branch guards and suitable output formulas; when justified, certify using directed reference or posterior intervals.

The evidence does not select another default intrinsic scalar, nor imply that q+16 is sufficient for arbitrary ODEs, that interval diagnostics are inexpensive, or that a controlled numerical winner remains best per unit work. Important unresolved practical questions are cost-aware comparisons of these diagnostics against independent higher-precision reruns inside adaptive solves, and robust branch-specific/global certification outside the strongly monotone or guarded analytic settings. Additional ODE runs should target a missing mathematical mechanism or test one such hypothesis, not inflate an already large catalogue.

No new solves or census entries were added for this synthesis. The [evidence ledger](evidence-ledger.json) enumerates the 19 latest canonical packets (including repeated-use dependencies and diagnostic/theorem scopes) and the two supporting theoretical obstructions. Prior exact receipt manifests and peer-audited proofs remain authoritative; this report neither supersedes their detailed statements nor authorizes deleting their source/history.
