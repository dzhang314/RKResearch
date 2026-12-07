# Separate cumulative coefficient and arithmetic channels by exact nonlinear three-path propagation

Status: independently audited mathematical proof, exact scaling/branch assumptions, source and final DSL compatibility fix; all 1,296 planned trajectories and 15,552 step checks passed. Zero new structural/application count, no Lean.

## 1. What is being compared?

A Runge–Kutta tableau is represented by intended mathematical coefficients \(A_*,b_*\) and rounded stored coefficients \(A_q,b_q\). Along a common fixed grid consider three paths, all beginning at the identical native-rounded initial state:
\[
x_n=\text{actual native output},\qquad
y_n^q=\text{exact stored-coefficient RK path},\qquad
y_n^*=\text{exact intended-coefficient RK path}.
\]
These compare the two implementation error mechanisms separately, without input quantization or true-flow truncation. Define signed vector errors
\[
e_n^a=x_n-y_n^q,\qquad e_n^c=y_n^q-y_n^*,\qquad
e_n^{a+c}=e_n^a+e_n^c=x_n-y_n^*.
\]
The coefficient channel is therefore the difference of two separately advanced exact numerical paths, not the difference of local defect norms and not the previous exact-flow-transported pathwise attribution. It is a contextual, problem-and-grid-conditioned quantity.

At each explicit step, native states \(U_i\), native stage clocks \(\widehat t_i\) and output \(x^+\) are available. Write \(k_i=f(\widehat t_i,U_i)\) for exact mathematical slopes evaluated at those native arguments, not rounded slopes produced by native execution. Stored and intended clocks are respectively \(\tau_i^q=t+h\sum_{j<i}a^q_{ij}\), \(\tau_i^*=t+h\sum_{j<i}a^*_{ij}\). Let
\[
r_i=U_i-x-h\sum_{j<i}a^q_{ij}k_j,\qquad
r_o=x^+-x-h\sum_i b^q_i k_i,
\quad \Delta A=A_q-A_*,\ \Delta b=b_q-b_*.
\]
Use \(d_i^a=U_i-Y_i^q\) and \(d_i^c=Y_i^q-Y_i^*\), where \(Y_i^q,Y_i^*\) are stages of the two exact numerical paths. The previous exact arithmetic recurrence gives
\[
d_i^a=e^a+r_i+h\sum_{j<i}a^q_{ij}\delta k_j^a,
\quad
\delta k_i^a=k_i-f(\tau_i^q,U_i-d_i^a).
\]
Then, **without subtracting two independently estimated total path errors**, the coefficient discrepancy directly satisfies
\[
\begin{split}
d_i^c&=e^c+h\sum_{j<i}
    \bigl[(\Delta a_{ij})\,k_j^q+a^*_{ij}\delta k_j^c\bigr],\\
k_i^q&=k_i-\delta k_i^a,\\
\delta k_i^c&=f(\tau_i^q,U_i-d_i^a)
   -f(\tau_i^q-\theta_i^c,U_i-d_i^a-d_i^c),\\
\theta_i^c&=h\sum_{j<i}\Delta a_{ij}.
\end{split}\tag{1}
\]
This follows immediately by subtracting the two exact stage equations. The output updates are
\[
\begin{split}
(e^a)^+&=e^a+r_o+h\sum_i b_i^q\delta k_i^a,\\
(e^c)^+&=e^c+h\sum_i\bigl[(\Delta b_i)k_i^q+b_i^*\delta k_i^c\bigr].
\end{split}\tag{2}
\]
The strictly lower triangular stage dependency makes these causal recurrences. Every arithmetic and coefficient clock displacement is included. Both exact paths use mathematical row sums of their own coefficient matrix. No ODE exact-flow oracle, tangent approximation, or implicit stage solve is needed.

## 2. The natural expression algebra

A polynomial triple is just a change of coordinates on the product algebra of the three value paths. At every intermediate value put
\[
(P,a_P,c_P) \ \longleftrightarrow\ (P,P-a_P,P-a_P-c_P).
\]
Addition is componentwise in the signed coordinates. Multiplication is forced by ordinary componentwise multiplication in the three original values:
\[
\begin{split}
P_{PQ}&=PQ,\\
a_{PQ}&=P a_Q+Q a_P-a_Pa_Q,\\
c_{PQ}&=(P-a_P)c_Q+(Q-a_Q)c_P-c_Pc_Q. \tag{3}
\end{split}
\]
It is the adjacent finite-difference algebra, not an arbitrary error model. For polynomial operations this coordinate transform is valid over every commutative ring; no factorial or division assumptions are required. More than two adjacent channels use the same law with base \(P\) minus all preceding differences. The channel labels here arise from the specified three paths; changing their order in a different attribution problem changes the individual channels but not their telescoping sum. The first difference uses base \(P\); the second uses corrected base \(P-a_P\). For analytic primitives use the exact stable paired identities from the preceding analytic-difference packet twice, at the two bases. Division requires both relevant nonzero denominators, and log/sqrt use their strictly positive guarded real branches. This is exact in real arithmetic; actual finite-precision evaluation of the three coordinates still depends on the expression program. In the linearized comparison, omit both product cross terms and use first derivatives at the corresponding approximate bases.

Directed interval evaluation of (1)–(3) encloses the exact channels by causal induction. Its stored/intended stage and output guards are verified using the corrected state enclosures. Independent direct interval stored and intended trajectories enter only separate reference overlap/rank/discrepancy audits afterward. A separate direct combined comparator uses the native→intended residual \(r_i^*=r_i+h\sum_j\Delta a_{ij}k_j\), similarly output, and clock shift \(\widehat t_i-\tau_i^q+\theta_i^c\). Its exact combined result minus arithmetic channel equals \(e^c\), but subtracting approximate combined and arithmetic estimates can lose a small coefficient channel. We report the distinction empirically.

## 3. Why a direct coefficient channel can be much more accurate

Here is a scoped bounded-finite-grid result, rather than an intrinsic ranking claim. Hold the intended tableau, model and finite explicit grid fixed; suppose all involved stage positions and their small perturbations lie in a fixed compact neighborhood on which the field and its first two joint time/state derivatives are bounded, including the segments used in the finite-difference integral. Set \(\delta=\max\{\|\Delta A\|_{\max},\|\Delta b\|_\infty\}\), the largest absolute coefficient change. For a fixed tableau, binary rounding implies \(\delta=O(u)\), but \(\delta\) itself is the sharper scale; all coefficient clock shifts are \(O(\delta)\). Causal induction in (1)–(2) gives \(d_i^c,e^c=O(\delta)\). If \(\delta=0\), the coefficient channel is exactly zero.

Suppose instead of the true stored base \(z_i=(\tau_i^q,Y_i^q)\) we use an approximate base \(\widetilde z_i\) with uniform absolute error at most \(\varepsilon\), while still using the correct coefficient deltas. Let the finite slope difference be \(\Psi(z,d)=f(z)-f(z-d)\), with \(d\) including time and state displacements. The fundamental theorem of calculus gives
\[
\Psi(z,d)=\int_0^1 Df(z-sd)\,d\,ds.
\]
Hence base perturbations at fixed \(d\) change it by \(O(\varepsilon\|d\|)\), and displacement perturbations change it by \(O(\|d-\widetilde d\|)\). The direct source term \(\Delta A\, [f(\widetilde z)-f(z)]\) changes by \(O(\delta\varepsilon)\); the base-dependent part of the slope difference changes by \(O(\delta\varepsilon)\) because the coefficient displacement is \(O(\delta)\). Induction over each finite causal stage and time step proves that the direct coefficient-channel estimate changes by only \(O(\delta\varepsilon)\) in exact arithmetic. In particular, when native base errors are \(O(u)\), the simplified coefficient-only predictor using the native stage and clock directly (zero arithmetic correction) has **\(O(\delta u)=O(u^2)\) absolute error**. This does not guarantee relative accuracy when the true coefficient channel is much smaller than \(\delta\).

The same scaling explains the finite precision advantage under explicit computational assumptions. Use working unit roundoff \(u_r\le u\), fixed finite stage/expression program, bounded base intermediates, uniform denominator/branch margins, correctly rounded stable primitives (expm1/log1p near zero), no exponent clipping. Compute the coefficient deltas directly from exact values (or certified narrow enclosures), rounding those *small differences* once, rather than first rounding the intended coefficients and subtracting two nearly equal values. Base intermediates are \(O(1)\) and coefficient-difference intermediates are \(O(\delta)\) by the adjacent pair identities. Every term of (3)'s coefficient component is \(O(\delta)\) or smaller. Its rounding contributes absolute \(O(\delta u_r)\), even if the final component is much smaller by cancellation. The analytic stable formulas have the same small-difference structure on the guarded compact sets. Native arithmetic residual recomputation and causal propagation at \(u_r\) has absolute error \(O(u_r)\) (differences of bounded base values); using those approximate arithmetic corrections therefore perturbs the coefficient-channel base by \(O(u_r)\). The preceding base sensitivity argument now gives direct triad coefficient absolute error \(O(\delta u_r)=O(u u_r)\), plus \(O(\omega)\) if the intended coefficient information has absolute interval uncertainty \(\omega\).

By contrast a separate estimate of the combined native→intended error and an estimate of arithmetic error can each have absolute \(O(u_r)\) error; their difference need not cancel those errors, even though its target is \(O(\delta)\) or smaller. Likewise individually advancing the two nearby paths at \(u_r\) and subtracting can have absolute \(O(u_r)\) error. These are scoped upper estimates, not universal strict lower bounds for those comparators. The triad scaling assumes the actual equations, finite fixed grid and bounded program, not worst-case stability over every problem or arbitrary coefficient perturbations. A relative \(O(u_r)\) direct coefficient guarantee additionally requires \(\|e^c\|\gtrsim\delta\) and negligible intended-coefficient uncertainty (e.g. \(\omega=O(\delta u_r)\)). There is no promise for suppressed or exactly zero coefficient leakage, unbounded coefficients as precision changes, long time instability, or branch failures. No cost claim.

### Sharp small calibration: exact cancellation and \(O(u^2)\) coefficient-only discrepancy

The \(O(u^2)\) native-base result cannot in general be strengthened just by evaluating the coefficient recurrence more accurately. Consider the consistent two-stage explicit tableau \(A=0,\ b=(1/3,2/3)\), step \(h=1/2\), and scalar calibration \(\dot y=y,\ x_0=1\). Its intended RK map is \(M_*(y)=3y/2\) (ordinary order one). At binary q≥2 nearest rounding without clipping, set \(u=2^{-q},\sigma=(-1)^q\). Both stored weights are scaled by \(\lambda=1+\sigma u/2\); this follows from rounding the \(4/3\) mantissa (remainder of \(2^{q+1}\) mod 3). The native stage slopes at the first step are both exactly one. The weighted sum rounds \(\lambda\) exactly to one: for the negative phase it is the midpoint \(1-u/2\) below one, rounding to even endpoint one; for the positive phase it is strictly below the midpoint above one. Thus \(x_1=3/2\) exactly, whereas \(y_1^q=3/2+\sigma u/4,\ y_1^*=3/2\). Therefore
\[
e_1^a=-\sigma u/4,\qquad e_1^c=\sigma u/4,\qquad
e_1^{a+c}=0.
\]
Both nonzero channels **cancel exactly in every precision**. Any unsigned norm sum, max or RSS of them is nonzero, even with perfectly known channel magnitudes. This duplicate-stage tableau is unrounded B-series equivalent to forward Euler, illustrating the representation-specific nature of these channels. It is a manufactured calibration of signed attribution, not a stage-count or application-error recommendation.

At the second step, supply the exact preceding coefficient error \(e_1^c\) and apply the otherwise exact coefficient-only recurrence (native rather than stored base). Its exact target and prediction satisfy
\[
e_2^c=\tfrac32e_1^c+\sigma u\,y_1^q/4
      =3\sigma u/4+u^2/16,\qquad
\widehat e_2^c=\tfrac32e_1^c+\sigma u\,x_1/4.
\]
Their discrepancy is exactly \(-u^2/16\), proving the preceding \(O(u^2)\) absolute scaling is sharp in this scoped calibration even without predictor rounding. Relative discrepancy is asymptotically \(u/12\). Independent exact rational plus native MPFR replay at each q=2,...,256 checks all 255 phase instances (128 positive, 127 negative), complete cancellation and sharp scaling. See verify_scale.py and scale-replay.stdout. No new ODE census credit.

## 4. Independent experiment

Reuse 14 existing benign structures from the polynomial and analytic panels, including mechanics, thermostat, optimization, electromechanical/thermal/chemical transport, ecological and Hamiltonian flow, and 96-component thermoelastic semidiscretization. No new census count. Same 12 method labels spanning p4–12, six for the high-dimensional model; q11/24/53/113 and 8/16 steps, horizon 8H. Both exact intended rational entries and certified narrow algebraic entry intervals come from the previously frozen table artifact. Compute exact rational endpoint differences \(\Delta A,\Delta b,\theta^c\) **before** rounding to working precision. If both endpoints round identically, exact RNE is certified; otherwise use rounded rational midpoint only as a practical approximation and count such fallback explicitly. The certified reference/triad still uses the entire exact intended interval (guarded), never the midpoint. Record maximum coefficient-delta interval width. For direct rerun, approximate intended coefficients and mathematical intended row clocks at q+16; advance both approximate paths separately. Same native-rounded initial state, no input quantization term.

Predictors: exact nonlinear triad at q and q+16 ("triad0","triad16"); direct combined nonlinear predictor at same precision then subtract the arithmetic estimate ("subtract0","subtract16", final subtraction exact dyadic for optimistic comparator); coefficient-only with no arithmetic correction at q and q+16; linearized triad q+16; direct independently separately advanced q+16 paths. Not equal work. Exact interval triad/independent direct reference use 448-bit Arb. Rational first-step identities independently checked for selected small p4 cases. Every channel norm, strict method rank and one-/ten-percent threshold uses exact squared interval norms; printed decimal relative ratios/radii are descriptive approximations rather than additionally upward-rounded decimals. Exact dot sign/cancellation flags and coefficient/arith dominance are evaluated on independent reference channel intervals. Compare combined method rankings to arithmetic norm only, coefficient norm only, unsigned sum, RSS and max of actual channel norms. Compare strict per-path coefficient prediction errors as well as medians, with matched true target. No population-level or intrinsic-score claim.

## 5. Full comparative results

The clean completed panel comprises all 1,296 planned paths and 15,552 steps on 14 previously counted structures. It passed 376,704 directed independent-reference component overlaps (all three channels) and 8 separate exact rational three-channel first-step checks. There were no guard, reference, predictor failures or unresolved norm denominators. Each native precision contributes 324 paths. There are 432 same-order strict method comparisons in each channel.

### Directly predicting the coefficient channel

| Coefficient predictor | Certified ≤1% of 1,296 | Median relative discrepancy | Maximum descriptive discrepancy |
|---|---:|---:|---:|
| Direct triad, q+16 | 1296 | \(2.8020\cdot10^{-14}\) | \(2.4154\cdot10^{-6}\) |
| Combined minus arithmetic, q+16 | 1293 | \(1.4264\cdot10^{-13}\) | .103765 |
| Linearized triad, q+16 | 1296 | \(1.9462\cdot10^{-13}\) | .00826176 |
| Coefficient-only, q+16 | 1275 | \(8.4407\cdot10^{-10}\) | .189699 |
| Direct triad, q | 1263 | \(3.3627\cdot10^{-9}\) | .266880 |
| Coefficient-only, q | 1250 | \(6.4730\cdot10^{-9}\) | .307902 |
| Combined minus arithmetic, q | 1108 | \(1.2382\cdot10^{-8}\) | 718.642 |
| Separate path reruns, q+16 | 1133 | .000355769 | 115.891 |

All these predictors, including the last with large relative errors, resolve all 432 coefficient **method ranks** correctly in this panel; thus rank concordance alone misses major differences in magnitude accuracy. The thresholds in the table are exact directed inequalities. Decimals are descriptive rounded enclosure-midpoint ratios.

The stronger matched comparison is between error norms of the predictors on the *same path and true target*. The direct q+16 triad is certified strictly better than combined-minus-arithmetic on 1,240/1,296 paths, worse on 55, unresolved on 1; the descriptive median ratio of their discrepancy magnitudes (subtraction/direct) is 17.7331, maximum 270,972. The direct triad is strictly better than the separate q+16 reruns on **all 1,296** paths, and better than the linearized triad on 1,291, worse on 5. The several strict reversals prevent a universal per-problem superiority claim.

One particularly weak channel occurs for the 3/8 method on the existing saturating consumer-resource model at q=113 and the finer grid: coefficient norm is only \(5.559\cdot10^{-7}\) times arithmetic norm. The direct triad relative coefficient discrepancy is approximately \(1.0202\cdot10^{-37}\), versus \(2.7643\cdot10^{-32}\) by combined-minus-arithmetic subtraction. A separate rerun can do much worse: on the existing reversible electrode model, 3/8 at q=113, its coefficient relative discrepancy is .622296 versus direct triad \(4.5209\cdot10^{-39}\). These are matched controlled illustrations, not representative probability statements.

The precision scaling is exceptionally consistent with §3's scoped theorem. The following **median relative discrepancies divided by their indicated unit-roundoff scale** are descriptive, not universal constants:

| Native q | Triad q+16 / \(u_r\) | Triad q / \(u\) | Coefficient-only q / \(u\) | Subtract q+16 / \(u_r\) | Separate rerun q+16 / \(2^{-16}\) |
|---:|---:|---:|---:|---:|---:|
| 11 | 1.878 | 1.896 | 2.853 | 30.021 | 20.044 |
| 24 | 1.875 | 1.853 | 2.882 | 31.261 | 28.440 |
| 53 | 2.103 | 1.887 | 2.746 | 41.102 | 28.045 |
| 113 | 1.988 | 1.835 | 2.745 | 31.547 | 22.699 |

Here \(u_r=2^{-(q+16)}\). Direct finite coefficient differencing and accurate small coefficient deltas preserve the *working precision* relative scale on ordinary non-suppressed leakages. Separate path reruns instead largely show a fixed relative accuracy floor as native precision grows with fixed extra bits. The combined-minus-arithmetic comparator shares residual calculations, so its numerical errors themselves often cancel, giving much better behavior than an independent path subtraction worst case; direct triad still has substantial consistent advantages. For q≥24 every native-q triad and coefficient-only path is already certified within 1%; their q=11 counts are 291/324 and 278/324 respectively. This fits the \(O(\delta u)\) native-base result, without requiring a good native-q arithmetic-error estimate: native-q arithmetic estimates themselves meet 1% in only 53/1,296 paths.

For the stored/intended algebraic intervals the largest displayed coefficient-delta endpoint width is \(9.334\cdot10^{-128}\). Every individual intended entry and every \(\Delta A,\Delta b\) working conversion in this panel has a certified unique endpoint rounding at both precisions (114,896 stage entries and 15,248 output slots counted per precision). Some nearly zero exact clock differences cannot be uniquely rounded from the separate entry enclosures: 108 at q, 80 at q+16. Those practical clock differences are explicitly midpoint approximations, not claimed correctly rounded; the exact interval certificate retains their entire enclosures. All 182,976 individually used intended-clock conversions for the separate q+16 rerun are uniquely rounded.

### How the actual arithmetic and coefficient errors interact

The independent exact stored/intended reference establishes the following interval-certified counts:
- Arithmetic norm dominates coefficient norm on 1,227 paths; coefficient dominates on 69. The descriptive coefficient/arithmetic norm ratio has median .060266, tenth percentile .000719, ninetieth .636900, maximum 7.42719.
- Their signed vector dot product is strictly negative in 648 paths and positive in 648. The combined norm is **smaller than both individual norms** on 18 paths. It is strictly less than half the unsigned norm sum on 39, and less than .8 of that sum on 221. (The latter comparison need not imply a negative dot product; directions also matter.) The descriptive combined/unsigned-sum ratio has median .962966 and tenth percentile .708565.

Even perfect knowledge of the two individual *norms* does not specify their combined norm. Against the 432 strict combined-error method comparisons, using actual arithmetic norm alone predicts 350 ranks, actual coefficient norm 268, max of the two 357, sum of norms 359, and root-sum-square 365. The full signed interval triad certifies all 432 ranks. This is an actual failure of unsigned aggregations on a matched finite panel, not a lower bound for every possible intrinsic accuracy index.

Practical q+16 direct triad arithmetic and combined errors are both certified within 1% on all 1,296 paths (median relative discrepancies \(1.7823\cdot10^{-6}\), \(1.7491\cdot10^{-6}\)); arithmetic ranks all 432, combined ranks only 414/432. Combined-minus-arithmetic gives the same combined rank count; the linearized comparator gives 416 and separate q+16 rerun 399. Do not infer a universal ranking advantage from better magnitude accuracy. Indeed each q+16 direct-triad combined rank miss must involve true combined norms within a factor \(1.01/.99\): if both approximate vectors have relative error ≤1%, their norms can reverse only inside that ratio. Near ties require a stronger certificate or a different decision criterion.

All exact interval three-channel norm boxes rank all 432 comparisons for each channel. Maximum displayed relative component-radius norm ratios are \(1.346\cdot10^{-66}\) arithmetic, \(1.270\cdot10^{-69}\) coefficient, \(1.378\cdot10^{-66}\) combined, owing partly to use of 448-bit directed interval arithmetic. This is a rigorous reference/certificate, not a claim of inexpensive execution or intrinsic problem-independent accuracy.

## 6. Reproduction

The previous signed_difference.py (SHA256 9d1c96448e8aef7d442bbd50c4340eb15eb5e57956a11a294a7f95073ed26d2d) and analytic_difference.py (SHA256 e4c148b3fa429b616d8901e25050dda9ec2049e537114d25a8f80e6d69b6d7e9), and all model/table artifacts in INPUTS.sha256, are immutable inputs. Python 3.12.16, gmpy2 2.3.2/MPFR4.2.2, python-flint0.9.0, SymPy1.14.0. From this directory:
```sh
sha256sum -c SOURCE.sha256
sha256sum -c INPUTS.sha256
python -B verify_scale.py | diff - scale-replay.stdout
set -o pipefail
python -B triad_channels.py tiny | python -B verify_receipts.py tiny
python -B triad_channels.py full | python -B verify_receipts.py full
```
An individual model can be replayed by "python -B triad_channels.py full MODEL | python -B verify_receipts.py block MODEL". The source emits exact sorted compact JSON receipts compressed with zlib and encoded base64, each carrying SHA256 of decompressed UTF-8 bytes (including trailing LF), raw-detail SHA, and counts. The verifier checks the decoded bytes, every per-model and pooled digest, and pooled summary.json bytes. The packet retains only the compact summaries and digests, not massive raw stage arrays.

The prior tiny 12-path/96-step replay (864 component overlaps, 2 exact rational identities) was reproduced after the final source guard fix with identical receipt hashes. An initial full execution stopped at the prior atlas DSL's preliminary denominator check on the new Triad value type; the compatibility fix checks the base sign, and the actual two paired quotient operations retain their separate corrected denominator guards. A standalone fixed cart-pole block independently matched its clean full block exactly. Nine earlier fully captured block hashes also agree byte-for-byte with the clean full rerun. All 15 final streamed envelopes were independently decompressed and SHA-verified. The clean completed full run, not the interrupted draft, defines the canonical results. Source SHA 3b7724b4853bfc9ef007394b220f08b2c5d6620f4ebdf7ae384d8202caf74402. Both theory and final source audits independently passed. No Lean, new census, equal-work or general population claim.
