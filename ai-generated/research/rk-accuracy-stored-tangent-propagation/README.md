# Cumulative arithmetic error for implicit RK: one fused residual solve

Status: independently audited written mathematics and numerical source; all 1,152 planned trajectories and 11,520 steps completed, with no predictor, reference, or branch failures. Exact directed interval comparisons, not a Lean proof. Same rotating monotone test systems as the sibling studies: this adds **zero** ODE census entries.

## 1. The cumulative error we wish to estimate

The earlier residual experiments estimated arithmetic errors made by one implicit RK step at its actual input. The earlier global experiment transported those local defects through the true ODE flow. Here the goal is a different and directly implementable comparison: the accumulated arithmetic error relative to a separately advanced exact trajectory of the **stored-coefficient RK method**, using the same fixed grid.

Let \(M_n\) be the stored one-step map on the chosen local implicit branch. Let \(x_n\) be the actual native states and \(\bar y_{n+1}=M_n(\bar y_n)\) the independent exact stored path, both starting at the same dyadic initial condition. Put
\[
e_n\coloneqq x_n-\bar y_n,\qquad d_n\coloneqq x_{n+1}-M_n(x_n).
\]
Then
\[
e_{n+1}=M_n(x_n)-M_n(\bar y_n)+d_n. \tag{1}
\]
We seek a predictor that uses only the available native stages, stored coefficients/clocks, and previous estimate. No true-flow variational oracle or exact stored stage root should be needed.

Write \(g=-f\), \(U\) for the actual computed stage array, and \(\mathcal E y\) for the vector repeating the input in every stage. Define
\[
F(U;y)\coloneqq U-\mathcal E y+hAg(U),\quad
r\coloneqq F(U;x_n),\quad G\coloneqq \operatorname{diag}(Dg_i(U_i)),
\quad J\coloneqq I+hAG.
\]
Kronecker actions on state components are implicit. Assume regular \(J\). A residual Newton correction and implicit tangent action are determined by
\[
JZ=r,\qquad JX=\mathcal E. \tag{2}
\]
For weighted output \(O_w\coloneqq x_n-hb^\top g(U)\), the local arithmetic error predictor and tangent at the approximate stage are
\[
\widehat d_w=x_{n+1}-O_w-hb^\top GZ,\qquad T_w=I-hb^\top GX.
\]
For reconstruction output \(O_r\coloneqq(1-\ell^\top\mathbf1)x_n+\ell^\top U\), with \(\ell^\top A=b^\top\), they are
\[
\widehat d_r=x_{n+1}-O_r+\ell^\top Z,\qquad
T_r=(1-\ell^\top\mathbf1)I+\ell^\top X=T_w.
\]
The equality follows by multiplying (2) by \(\ell^\top\). In the exactly stiffly accurate stored cases \(\ell=e_s\). These predict (1) by the signed recurrence \(\widehat e_{n+1}=T\widehat e_n+\widehat d\).

## 2. One right-hand side suffices

The separate tangent matrix is unnecessary for propagating a single cumulative error estimate. Instead solve
\[
JW=r+\mathcal E\widehat e_n. \tag{3}
\]
In exact arithmetic \(W=Z+X\widehat e_n\). Thus the identical signed update is
\[
\begin{aligned}
\widehat e_{n+1}^{(w)}
 &=\widehat e_n+(x_{n+1}-O_w)-hb^\top GW,\\
\widehat e_{n+1}^{(r)}
 &=(1-\ell^\top\mathbf1)\widehat e_n+(x_{n+1}-O_r)+\ell^\top W.
\end{aligned} \tag{4}
\]
This is one block right-hand side regardless of the state dimension, rather than one residual plus one right-hand side per tangent direction. It still requires the full implicit-stage Jacobian action/solve. Its direct meaning is one Newton linearization at the available native stages, for the **shifted corrected input** \(x_n-\widehat e_n\), followed by subtracting the linearized corrected output from \(x_{n+1}\). For any constant residual correction \(O_\mu=O_w+\mu F\), the difference in the predicted corrected output is exactly \(\mu(r-JW+\mathcal E\widehat e_n)=0\). This invariance concerns the same native state, stages and output, in exact arithmetic; it does not imply equal finite-arithmetic estimates or equal native trajectories under different output programs.

For linear stages the corrected-input Newton model is exact. With exact predictor arithmetic, induction from \(\widehat e_0=0\) recovers the exact cumulative stored-path difference. For nonlinear stages, the local correction error includes the second-order Newton remainder (when a regular root and derivative bounds hold), plus transport of prior estimation error. There is no unqualified global or relative accuracy guarantee. This is a problem-conditioned diagnostic, not an intrinsic tableau score.

## 3. Independent exact stored-path reference

Use the same positive definite rotating damping and optional radial cubic as the preceding sibling packet, with four damping/rotation regimes, cubic coefficient \(\eta=0,4\), horizon \(1/2\), 4 or 16 steps, native precisions 11,24,53,113, weighted/reconstructed outputs, and nine Gauss/Lobatto-clock frontier/Radau designs in three \(N=2,4,6\) blocks (orders 4–13).

The stored path is validated in fixed-dyadic interval arithmetic at scale \(2^{-352}\). Linear steps use the independently certified stored-map matrix action. For a nonlinear interval input box \(Y\), choose an exact dyadic center \(y_c\), certified center root enclosure, exact dyadic approximate stage array \(U_0\), and inverse preconditioner \(L\). Define \(\alpha=\|L F(U_0;Y)\|_\infty\); choose \(\rho=4\max(\alpha,2^{-352},\text{distances to target root enclosures})\). Certify
\[
\beta=\|I-LJ(U_0)\|_\infty
+h\|L\|_\infty\|A\|_\infty\eta
(12\|U_0\|_\infty\rho+6\rho^2)<1/2,\qquad
\alpha+\beta\rho\le\rho.
\]
This gives a uniform contraction mapping the stage ball into itself for every input in \(Y\). The certificate includes any specified target root enclosures completely. Bound the output by the center output plus interval derivative action on \(Y-y_c\); intersect with the naive interval weight formula and stiff reconstruction whenever applicable. Connect native and reference roots by a common uniform tube over their input hull. If that fails, subdivide the input-center segment, at most depth 8; also certify the full reference input box. Retain any uncertified paths/failures in counts but exclude them from comparative statistics. All realized nonlinear steps in this run passed the full-hull connection.

Oracle controls (separate from practical predictors) use interval inverse actions with the Neumann remainder \(\beta/(1-\beta)\), on the actual native stage and/or the exactly certified stored root. The identity
\[
(I+hG_UA)(G_UX_U-G_*X_*)=(G_U-G_*)X_*
\]
and its output consequence independently check the shift in tangent between these two stages. For linear steps the exact local defect, tangent matrix and all three oracle cumulative estimates must overlap the independently propagated exact reference at every step. Full replay passed 5,760 linear tangent checks, 17,280 linear cumulative overlap checks, 11,520 certified tangent actions, 5,760 nonlinear shift identities, 5,760 uniform reference input tubes and 5,760 full-hull branch connections. Maximum reference box width was \(6.05\cdot10^{-100}\); maximum reference contraction bound \(4.51\cdot10^{-99}\).

The practical predictors compute their damping, residual, Jacobian, solves, output corrections and signed accumulation at literal q, q+8, q+16 or q+32 MPFR precision. All available native states/stage arrays and stored dyadic coefficients are preserved exactly at those working precisions. For efficient comparison only, the instrument shares one elimination over four right-hand sides (separate residual, two tangent directions, fused column). Pivot and per-column arithmetic is independent of other right-hand sides; all 4,608 first-step standalone fused solves agreed bit for bit with the instrument's fused column. The practical fused implementation needs only its column. No wall-time or equal-work superiority is asserted.

## 4. Results

No path/step/predictor/branch failures or unresolved relative denominators. The exact stored-path cumulative error and the prior true-flow transported error are distinct mathematical targets even in this controlled panel: the ratio of their Euclidean norms has median effectively 1, but the descriptive interval-midpoint ratio reaches 10.2152, and 16 of 1,152 strict pairwise ranks differ. The comparison is not between separately advanced true/intended-coefficient numerical trajectories.

The experiment ranks methods within matched \(N\), damping/rotation regime, cubic setting, mesh, precision and output program. There are 1,152 strict comparisons, of which 384 compare the equal-order Gauss and Lobatto-clock designs; other within-block pairs can have different order. All norms/thresholds/ranks use exact directed interval boxes. Relative-error medians and ratios are descriptive ratios of interval midpoints; the 1% and 10% certificates instead use the upper numerator and positive lower denominator.

| Practical predictor | Correct ranks of 1,152 | Same-order ranks of 384 | Certified within 1% | Certified within 10% | Median relative vector discrepancy |
|---|---:|---:|---:|---:|---:|
| Fused, q | 775 | 259 | 16 | 135 | .76455 |
| Fused, q+8 | 1144 | 380 | 986 | 1149 | .0026064 |
| Fused, q+16 | 1152 | 384 | 1119 | 1152 | .000011165 |
| Fused, q+32 | 1152 | 384 | 1119 | 1152 | \(2.18\cdot10^{-10}\) |

The separate residual-plus-tangent method has the same total ranks and threshold counts at these four working precisions (one fewer same-order correct at q). At q+16 its descriptive median discrepancy is virtually identical. The fused/separate relative discrepancy ratio has median 1, tenth percentile .99999457, ninetieth percentile 1.00001495, maximum 2.79586: the estimators are not asserted bitwise equivalent in finite arithmetic. q+16 has all 864 paths at q=24,53,113 within 1%, and 255/288 at q=11. The largest q+16 discrepancy is .033932; increasing extra bits to +32 does not reduce the count of 33 low-native-precision paths outside 1%. This is consistent with a nonlinear linearization floor, not evidence of failed reference certification. The oracle using exact residuals at native stages also achieves 1119/1152 one-percent certificates; the oracle additionally taking the actual local defect and exact-root tangent reaches 1136/1152.

A sum of **unpropagated unsigned local norms**, even using the actual local arithmetic errors, ranks 796/1152 (274/384 same order). The signed stored-map propagation, not a larger ensemble of static scores, is the decisive difference here. The separate prior true-flow channel is computed only to quantify the change in target; no actual reference or exact-flow derivative enters the practical predictors.

These observations motivate practical diagnostics with a little extra working precision and signed residual propagation; they do not justify a universal choice of extra bits, an ODE-independent score, or population-level superiority. The benchmark is one matched vector-field mechanism, not nine independent applications.

## 5. Reproduction

Sibling source `rk-accuracy-rotating-monotone-global/rotating_global.py` must be byte-identical to the hash in `INPUTS.sha256`. Python 3.12.16, gmpy2 2.3.2 / MPFR 4.2.2, SymPy 1.14.0 were used. From this folder:
```sh
sha256sum -c SOURCE.sha256
sha256sum -c INPUTS.sha256
PYTHONDONTWRITEBYTECODE=1 python -B stored_tangent.py tiny
PYTHONDONTWRITEBYTECODE=1 python -B stored_tangent.py full
```
Full mode emits four compact exact JSON receipt lines, after individual \(N=2,4,6\) blocks and the final combined block. Optional full 2, full 4 or full 6 reproduces a single block. The final line is kept verbatim in `summary.json` including LF. `block-digests.json` preserves SHA-256 of each complete block receipt line and raw-detail hash, plus tiny replay detail digest. This preserves exact deterministic replay evidence without duplicating large step arrays or per-block receipts. The tiny run had 48 paths/480 steps, all checks passed. Both mathematical and source audits independently confirmed the fused/previous reference logic. No native compiler proof.
