# Higher-order binary quantization leakage

The binary consistency RMS in FACTORS.md is not sufficient on its own.
This note extends it without introducing a precision window and tests
the extension in exact coefficient-only evaluations.

## Controlled counterexample

Consider the two positive three-stage order-two tableaux with the same
b=(1/4,1/4,1/2), and nonzero strictly lower-triangular entries
(a21,a31,a32)=(1,1/4,1/4) and (1/3,1/12,3/4), respectively.

Both have b^T 1=1, b^T c=1/2, b^T Ac=1/8 and b^T c^2=3/8.
Consequently they have identical principal error vectors, identical
stability polynomials 1+z+z^2/2+z^3/8, absolute path sum 13/8,
output weight 1-norm 1, and order-condition relative sensitivity
(1,2), by positivity and homogeneity. Their binary consistency
RMS values are both zero. But the first is entirely dyadic, whereas
the second has scaled coefficient-rounded chain-weight defects of
alternating sign, exactly +/-1/16 for both orders two and three at
every binary precision q>=2. The rounded stability polynomial
difference is +/-2^(-q)(z^2+z^3)/16. At z=-1/2 the absolute
output difference is 2^(-q)/128. The exact arithmetic replay
verifies q=2,...,128, as well as the matching tree weights.

## A hierarchy of quantization defects

Let theta vectorize the tableau coefficients, theta_q round them
individually to q binary significand bits, and let E_q=2^q(theta_q-theta).
For j<=p, let F_j be the order-j vector of elementary-weight residuals,
divided by the usual tree symmetry factors. With J_j=DF_j(theta),

    2^q F_j(theta_q) = J_j E_q + O(2^(-q)).

For rational theta, E_q is eventually periodic. Define the order-j
quantization leakage as the long-run RMS Euclidean norm of J_j E_q.
Each coordinate measures the actual correlated coefficient rounding,
rather than a worst-case independent perturbation. At j=1 this
recovers binary consistency RMS, and at j=2 it is the RMS of the
scaled linearized b^T A 1 defect. The leading coefficient-only
local error has a corresponding step-size power on generic vector
fields. This is a linear-in-unit-roundoff expansion; if a linear
leakage vanishes, higher powers of unit roundoff can still matter.
Higher-order leakage is especially useful when consistency is exact
or actively enforced by the implementation.

An exact second-moment formulation avoids enumeration of the full
joint period. Set Sigma=mean(E_q E_q^T) over the eventual cycle.
Squared leakage is tr(J_j Sigma J_j^T). For two individual scaled
error sequences a_i and b_i of periods L,M, let g=gcd(L,M).
By the Chinese remainder theorem, their mean product over lcm(L,M)
is

    sum_{r=0}^{g-1}
       (sum_{i mod g=r} a_i)(sum_{j mod g=r} b_j) / lcm(L,M),

where individual sums are taken over one complete respective period.
This requires individual cycles instead of their product.
It still may be costly for very large individual periods.
The code computes exact order-two RMS for 47 of 48 tableaux using
an individual-cycle cap of 2,000,000. For the extreme ERK5 u=100
case, some individual periods exceed billions; use the explicitly
marked sample RMS over q=13,...,65, excluding held-out q=24,53.
All order-one values are exact, and the covariance identity agrees
with the previously computed exact order-one sums wherever the
individual cycles fit the cap.

## Experiments

Include both counterexample tableaux and the original 46.
Evaluate the rounded coefficients at 192-bit precision and subtract
the corresponding unrounded-tableau step increment with the same
starting value. Separately subtract the vector
h*(sum_i R_q(b_i)-1)*f(y), the first-order consistency drift.
Normalize the residual by h^2 times ||Df(y)f(y)|| and by unit
roundoff. The directional derivative is obtained by a centered
high-precision finite difference, not used in the RK solves.
Skip exactly zero normalization cases. There are 29,664 measured
cases across 26 ODEs, 3 step scales, 24/53 bits and up to 4 starts.
No arithmetic error in the tested low-precision tableau evaluation
is intentionally included; this isolates coefficient quantization.

Median correlation across 52 problem/precision cells, using
median errors across initial states:

| step divisor | first-order RMS vs raw (all) | second-order RMS vs subtracted residual (all) | second-order RMS vs raw (zero-first-order subgroup) |
|---|---:|---:|---:|
| 1 | .815 | .797 | .861 |
| 8 | .838 | .794 | .864 |
| 64 | .851 | .796 | .864 |

There are 15 non-Euler methods with exact zero first-order RMS.
Nine have nonzero order-two RMS. In this subgroup, the first-order
measure is completely constant and has no ranking power. The
second-order measure correlates .86 despite the variety of systems.
All 15 exact order-two values fit the individual-cycle cap.

For the nonzero precision-specific linearized order-two coefficient
defects, the median relative deviation of the normalized measured
residual from the predicted defect is about .0375, .00463, .000577
as the step shrinks. The 90th percentile is .50, .082, .0098;
the far tail is large, particularly for extreme tableaux, so the
asymptotic expansion is not a universal quantitative approximation.
For the nondyadic paired method on the linear decay test at the
smallest step scale the observed normalized residual is .0611572
versus prediction .0625, at both precisions; the dyadic pair is exact
zero.

The hierarchy is informative, but do not yet select all orders as
independent scorecard measures. Test whether a small number of
summary measures suffices on independent methods and actual
applications. In particular, higher-order leakage in methods
having zero first- and second-order leakage remains to be examined.

## Reproduce

After the previous study:

    python quant-leakage.py
    python quant-pair-validate.py
    python quant-leakage-test.py
    python quant-leakage-analyze.py
    python quant-leakage-aggregate.py

The compact gzip contains group counts, medians and quantiles, with
the raw SHA-256 and full deterministic regeneration code. Exact
mean-square values are stored as rational strings, and uncomputed
extreme values are null.
