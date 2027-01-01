# Independent order-twelve storage and anchoring controls

Extend the midpoint comparisons to two already exact-arithmetic-verified 25-stage algebraic tableaux: the nearby Feagin12 family representative and Ono12. Their coefficients are evaluated from the original algebraic coefficient fixtures, not independently truncated source decimals. The two constructors share m-symmetry structure, so they are not counted as independent samples of every possible high-order construction. Compare with Euler extrapolation, minimum-width midpoint extrapolation and a 67-stage alternative midpoint grid (1,2,3,4,6,17). These five methods use a common budget of 268 evaluations, respectively 10, 10, 4, 6 and 4 uniform steps over the same horizon 1/8. The 15 exact-solution control systems are the same ones as in the midpoint joint study; no new application mechanisms are claimed.

At 512 and 1024 bits the algebraic evaluations independently produce identical coefficient storage at q=24,53,113. Numerical execution references at 512 and 1024 bits agree within 1e-120 absolute error; this is a numerical guard, not interval certification of every trajectory. Separate exact residuals of the rounded rational tableaux are computed through grade four using the existing recurrence.

Median storage-only errors (direct / anchored):

| Method | q24 | q53 | q113 |
|---|---:|---:|---:|
| Feagin12-nearby | 4.51e-10 / 1.54e-10 | 1.48e-19 / same | 1.70e-37 / same |
| Ono12 | 1.69e-9 / 1.50e-9 | 2.82e-18 / same | 1.54e-36 / same |
| Euler | 2.57e-4 / 7.26e-6 | 2.44e-14 / 2.26e-14 | 1.03e-30 / 1.36e-33 |
| Midpoint | 3.58e-8 / 3.40e-10 | 1.05e-16 / 2.82e-18 | 1.12e-34 / 5.88e-38 |
| Alternative midpoint | 3.66e-9 / 8.14e-11 | 1.05e-18 / 3.38e-20 | 5.85e-36 / 3.30e-38 |

The algebraic methods have exactly zero stored consistency defect at q53 and q113; anchoring consequently makes no storage-only difference at these precisions. Both have the same nonzero consistency defect at q24, yet their median storage errors differ by 3.74x: the other residuals matter. In particular the absolute first-order residual cannot rank methods with zero or identical defects. Across the 225 matched cases, anchoring improves 148 storage errors, with 60 exact ties for the algebraic methods at q53/q113. Most total-error improvements are much smaller owing to truncation and actual arithmetic. At q53 the median total errors for the algebraic and two midpoint constructors are all on the order of 6e-17, despite widely different storage-only medians. Euler is much worse.

These are controlled finite-precision results, not a broad population sample or a universal ranking. Retain the lowest nonzero signed residual, its grade, and separate arithmetic/truncation channels.

Reproduce with `python algebraic_storage_p12.py`. Exact source fixtures are in the two original reconstruction packets; results are in `algebraic-storage-p12.json.gz`.
