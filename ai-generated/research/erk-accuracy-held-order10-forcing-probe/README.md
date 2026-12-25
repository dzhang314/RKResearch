# A forcing-only repair of the Zhang10 shared-estimator blind spot

This is an adaptive execution experiment, not an embedded-pair existence result or an order certificate. It supplements the neighboring [shared-stage estimator study](../erk-accuracy-held-order10-embedded/README.md). The primary coefficients use the exact decimal source there with three first-tap synchronizations (stage 4 to stage 2, stage 15 to stage 3, stage 16 to clock one). The original shared direction remains the same; all ten lower quadrature residuals on this three-row rational fixture are smaller than 10^-72.

## Exact probe calibration

On the eleven distinct clocks, the linear functional with zero moments through degree nine and degree-ten moment equal to the primary signed quadrature error is uniquely specified: each coefficient is that error divided by the product of its ten clock differences. This is the divided-difference formula. The sharp operator norm from independently bounded absolute sample perturbations to scalar probe error is the sum of absolute weights, multiplied by the step length. Exact rational calibration gives:

| Probe | Extra forcing samples | Sample-noise gain |
|---|---:|---:|
| Original eleven distinct clocks | 0 | 225.32507745 |
| Replace stage-13 clock in probe only by 0.018 | 1 | 5.45545199 |

The reduction is 41.30-fold. The exact signed degree-ten calibration is -1.429191031543e-6. This is not a bound on the accuracy of the full method. Applying the original clock weights to full stage derivatives using the first representative per clock has a nonzero grade-three chain coefficient -1.0086226e-4; hence it is not generally a high-order embedded estimator. The probe is only for a separately available additive time forcing.

## Executed adaptive test

The 736 completed runs cross precision levels 8, 12, 16, 30 and 55 decimal digits (mpmath binary multiprecision with decimal-digit settings), eleven ODEs in the main grid, and a low-precision subset. The primary result is always the same coarse Zhang10 step. Compare the shared estimator, shared plus the zero-extra forcing probe, shared plus the one-extra forcing probe, and step doubling. In the two augmented modes take the maximum of the scaled channel estimates and the minimum of the two channel-specific step-size proposals. The shared exponent is 1/9 and the forcing exponent is 1/11. Pure autonomous controls have no extra forcing probe. The affine control exposes its constant forcing. Full RHS evaluations include rejected trials and cached first derivatives; the forcing sample already computed by each RHS is reused, and any new forcing sample is counted separately. Local errors are evaluated against the analytic flow at 90 decimal digits, starting from the actual numerical input to each accepted step; final errors use the analytic endpoint. Local false accept means scaled actual local error greater than one on an accepted step. This is not a guarantee of global tolerance satisfaction.

All 108 configurations with nonconstant forcing completed. Results:

| Estimator | False accepts | Configurations with false accepts | Full RHS calls | Additional forcing samples |
|---|---:|---:|---:|---:|
| Shared | 181 | 45 | 28723 | 0 |
| Shared + zero-extra | 0 | 0 | 33335 | 0 |
| Shared + one-extra | 0 | 0 | 33098 | 2074 |
| Step doubling | 0 | 0 | 58852 | 0 |

At equal tolerances, even charging the extra forcing sample as one full RHS evaluation, median total call counts for the zero- and one-extra probes are respectively 34.0% and 36.2% of step doubling. At matched sampled endpoint-error targets (the grid of tolerance levels actually used, retaining only group/target pairs attainable by both arms), each augmented arm used less work than step doubling in all 95 jointly feasible comparisons. Median ratios again 34.0% and 36.2%. These are discrete sampled work comparisons, not continuously optimized efficiency frontiers or a universal benchmark. For strongly coupled forcing, doubling can be preferable at the same tolerance. The arithmetic benefit of the extra sample does not imply fewer adaptive steps.

## Actual rounded probe arithmetic

To distinguish sample gain from realized arithmetic error, evaluate the two probes on exp(t) at four start times and 13 dyadic step sizes, five precision levels (260 paired comparisons). Compare each rounded evaluation to its own 110-digit probe value, not to the primary method's truncation error. One-extra has smaller arithmetic error in 257 of 260 pairs. At 16 decimal digits, for h=1/2, all four zero-extra evaluations have relative arithmetic errors between 2.49 and 2.97, while the one-extra errors are between 0.0196 and 0.0606. At still smaller steps both become noise dominated. At 8 and 12 digits neither achieves 10% relative accuracy in this grid; at 55 digits both do for all pairs. Thus even a much better-conditioned probe is subject to fundamental cancellation as the high-order signal shrinks.

The experiment supports separate treatment of time forcing, nonlinear/linear estimator visibility, and finite-precision conditioning. It does not recommend attaching this probe blindly to arbitrary RHS functions, nor claim that its sample-noise gain is a general RK stability metric.

## Replay

Run in this directory (requires Python and mpmath):
- `python adaptive_probe.py`
- `python adaptive_probe.py --low`
- `python probe_roundoff.py`
- `python summarize.py`

The latter checks exact rational calibration, lower quadrature moments, gain bounds, full-derivative chain contamination and the observed run counts. Data and summary are retained; no new Lean claim.
