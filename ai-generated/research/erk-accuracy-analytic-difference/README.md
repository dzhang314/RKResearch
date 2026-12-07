# Stable analytic finite-difference propagation for stored explicit RK maps

Status: mathematical/source audits independently passed; full existing analytic-structure holdout completed. All 1,248 literal trajectories and 14,976 steps passed. No new ODE census entries, no Lean.

## 1. Exact finite differences through analytic expression programs

Reuse the acyclic explicit RK stage/output discrepancy recurrence from erk-accuracy-nonlinear-difference (stored mathematical row clocks, actual rounded native clocks, cumulative native minus separately advanced exact stored path). The only change is to compute the nonlinear slope difference through analytic primitives, rather than polynomial monomials.

Let \(P\) be the base value at the actual native stage/time and \(dP=P-P_*\) its difference from the corrected state/time expression. Keep the exact product rule \(d(PQ)=P\,dQ+Q\,dP-dP\,dQ\). The following exact identities avoid premature subtraction of nearly equal result values:
\[
\begin{aligned}
d(P/Q)&=\frac{QdP-PdQ}{Q(Q-dQ)},\\
d(\exp P)&=-\exp(P)\operatorname{expm1}(-dP),\\
d(\log P)&=-\operatorname{log1p}(-dP/P),\\
d(\sqrt P)&=\frac{dP}{\sqrt P+\sqrt{P-dP}},\\
d(\sin P)&=2\cos(P-dP/2)\sin(dP/2),\\
d(\cos P)&=-2\sin(P-dP/2)\sin(dP/2),\\
d(\sinh P)&=2\cosh(P-dP/2)\sinh(dP/2),\\
d(\cosh P)&=2\sinh(P-dP/2)\sinh(dP/2),\\
d(\tanh P)&=\frac{\sinh(dP)}{\cosh(P)\cosh(P-dP)}.
\end{aligned}
\]
For division require nonzero base and corrected denominators. Logarithm and square root use their positive real branches (strict positivity in this panel). Integer powers use pair multiplication/inversion. These are exact mathematical identities; the finite rounded base values and difference evaluation programs introduce their own numerical errors. A linearized mode instead applies actual first derivatives at the base arguments and omits product cross terms. Literal direct subtraction at the same working precision is the comparison. The paired operations also operate on directed Arb intervals, giving valid exact slope discrepancy enclosures for all admitted base/corrected arguments.

A useful independent scalar calibration is the removable analytic function
\[
H(x)=\operatorname{exprel}(x)=\int_0^1 e^{sx}ds
=\sum_{n\ge0}\frac{x^n}{(n+1)!},
\]
including \(H(0)=1\). Its reciprocal is well-defined on the real line. Near zero evaluate a paired truncated power series instead of dividing by a vanishing base or corrected argument. If \(R\ge\max(|P|,|P-dP|)\), keep terms through n=N and bound the omitted base series by
\[
\frac{R^{N+1}}{(N+2)!}\frac1{1-R/(N+3)}
\]
and difference series by
\[
|dP|\frac{R^N}{(N+1)!}\frac1{1-R/(N+2)}.
\]
The difference bound follows from \(P^n-Q^n=(P-Q)\sum_{j=0}^{n-1}P^{n-1-j}Q^j\), then \(n/(n+1)!\le1/n!\). The linearized derivative tail obeys the same bound. These geometric bounds hold when their ratios are below one; the scalar calibration restricts R≤1/2. For Arb both omitted tails are added as signed error radii to the paired base and difference enclosures; reciprocal uses the guarded quotient identity. For MPFR, the scalar series's truncation threshold is chosen at 20 bits beneath working precision, with no claimed correctly rounded primitive. This is a purely mathematical removable-function check, not an additional biological model or application count.

## 2. Independent controlled validation

The exact primitive identities are checked at 108 rational point/difference configurations across exp, log, sqrt, trigonometric, hyperbolic and division operations. The exprel/reciprocal calibration checks 48 interval identities at exact zero, nonzero, and tiny 2^-113 differences against direct Arb expm1 quotient with the exact zero extension.

Thirteen literal existing analytic formulations are selected: four prior cosmological/electrothermal/electrochemical/constitutive-mechanics fields; free-surface conservative and primitive coordinate charts, entropic-transport flow, logarithmic Cahn–Hilliard; and cart-pole, point-vortex, saturating ecology, coupled phase ring and sine-Gordon from the existing atlas. The primitive shallow-water chart receives no independent weight in primary results. The other formulations were already present as mechanisms or constitutive variants; **zero new structural count**. Source fields reused, atlas restricted DSL evaluated through typed arithmetic; the declared native expression program can differ in operation ordering/primitive evaluation from previous studies, so no claim of reproducing previous implementation bit for bit.

Same 12 method labels, native precisions 11/24/53/113, horizon 8H, grids 8/16 steps; exact prior rounded A,b from the frozen table artifact. Initial reference input is exactly the same native-rounded initial value. Practical modes paired, naive and linearized as prior polynomial study (native and extra 16 where specified), plus independent q+16 direct rerun. No exact-residual oracle for analytic functions in this study. Directed 448-bit Arb paired recurrence encloses exact stored cumulative error, independent direct stored path references audited afterward. Physically required prior affine domain guards and real log/denominator/sqrt validity retain failures rather than silently clip. A bounded panel runaway guard 2^20 also retained. Method ranks same-order only; all threshold claims use exact squared interval norm inequalities. Printed relative/radius decimals are descriptive approximations to interval ratios, not outward-rounded decimal bounds.

## 3. Full results

All 1,248 literal trajectories, 14,976 steps, 84,096 independent component interval overlaps, 108 analytic primitive and 48 removable-integral calibration identities passed. No guard/reference/predictor failures or unresolved norm denominators. Primary statistical subset excludes the exact shallow-water primitive coordinate alias: 12 existing formulations, 1,152 paths, 13,824 steps, 74,880 component overlaps, 384 same-order strict comparisons. The remaining 96 chart-variant paths are retained in literal and separate nested diagnostics, not counted again in the primary sample.

| Error predictor (primary) | Correct ranks (of 384) | Certified ≤1% (of 1,152) | Median relative discrepancy | Maximum descriptive discrepancy |
|---|---:|---:|---:|---:|
| Paired, q+16 | 384 | 1152 | \(1.0798\cdot10^{-6}\) | \(4.7375\cdot10^{-5}\) |
| Naive subtraction, q+16 | 384 | 1152 | \(1.3365\cdot10^{-6}\) | \(6.1585\cdot10^{-5}\) |
| Linearized, q+16 | 384 | 1152 | \(2.2901\cdot10^{-6}\) | .00519073 |
| Direct rerun, q+16 | 383 | 1152 | \(1.5592\cdot10^{-5}\) | .000240238 |
| Paired, q | 331 | 143 | .0820920 | 2.47783 |
| Naive subtraction, q | 331 | 99 | .0916104 | 7.96497 |

Primary directed pair certificate norm boxes resolve all 384 strict ranks. Largest displayed relative-radius upper-ratio approximation \(8.727\cdot10^{-75}\), dependent partly on the high 448-bit enclosure precision and small bounded test horizons; not a low-cost practical guarantee. All q+16 modes also certify 10% on every path. As in the polynomial panel, most improvement over linearization occurs at native q=11: primary paired median \(8.5912\cdot10^{-7}\), max \(2.5128\cdot10^{-5}\); linearized median \(3.7371\cdot10^{-5}\), max .00519073. At q≥24 their medians are nearly identical. The full paired correction modestly improves on literal subtraction in aggregate, not a universal strict ranking advantage. Same-q residual reevaluation remains inaccurate; no analytic exact-residual oracle is claimed in this packet.

The practical point is that the exact nonlinear signed recurrence and stable expression differences extend beyond polynomial fields with rigorous analytic guards. The direct high-precision rerun is a strong baseline and no equal-work/runtime comparison was made. Neither estimator certifies intended-coefficient truncation error or yields an intrinsic score for an arbitrary ODE family.

Tiny: 12 paths, 96 steps, six strict ranks and all checks passed. Detail SHA 129889e3fdf2034e7a4ad97b2e306220b6bf2503834bae28ebae56152b1fddd2. During collection of the full streamed receipts, the viscoplastic block's line interleaved with progress output; that single 96-path block was independently replayed to recover its complete exact receipt. No other duplicate raw data retained.

## 4. Reproduction

Dependency prior signed_difference.py exact SHA256 9d1c96448e8aef7d442bbd50c4340eb15eb5e57956a11a294a7f95073ed26d2d; existing model/source/table hashes in INPUTS.sha256. Python 3.12.16, gmpy2 2.3.2/MPFR4.2.2, python-flint 0.9.0, SymPy1.14.0. From this folder verify SOURCE.sha256 and INPUTS.sha256, run "PYTHONDONTWRITEBYTECODE=1 python -B analytic_difference.py tiny" or "full" (optional model ID). Full emits calibration, each exact per-model receipt, and final combined JSON receipt with primary chart-excluded summary. summary.json stores the final line verbatim including LF; block-digests.json stores complete/raw hashes of each block plus tiny/calibration. Source SHA e4c148b3fa429b616d8901e25050dda9ec2049e537114d25a8f80e6d69b6d7e9. All independent proof and source audits passed. No compiler, no new application count.
