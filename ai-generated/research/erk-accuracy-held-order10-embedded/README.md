# Embedded feasibility and adaptive error visibility for Zhang10

This extends the December 24 fixed-work held-constructor study on
Zhang's 16-stage, order-10 numerical-search candidate. The decimal
tableau is the author's public
[Zhang10 export](https://raw.githubusercontent.com/dzhang314/rktk/master/methods/Zhang10.txt),
SHA-256 9d0d4d02c123a3b554c5d7bd2fea77e86f7b80b69cb52f514f8a42fa85f64879.
The numerical candidate is not asserted to be an exact order-10
construction.

## Reweighting obstruction

For a specified stage matrix, the order conditions for output
weights are linear. The difference between two output vectors of
order at least nine must annihilate every Butcher weight vector
through order nine.

The integer interval replay `node certify.cjs Zhang10.txt` encloses
all 486 tree vectors for order at most nine and certifies full column
rank 16, even under independent coefficient perturbations of radius
1e-11. If one appends a stage at the computed endpoint (the primary
weights as the new row), the same rank calculation certifies full
column rank 17, including independent perturbations of the primary
weights used in the endpoint row. The smallest pivot bounds are
reported in `certificate.json`. Consequently, **conditional on an
exact order-10 method in the box**, there is no distinct order-nine
companion by merely changing the output weights in either stage
matrix. An endpoint stage is a particular additional stage, not a
general impossibility with one more stage.

At order eight, 15 independent rows yield a near-null direction
with support concentrated on stages 3, 10, 11, 14, 15 (one-based).
The residual on all order-eight-and-below equations for the
unchanged decimal data is less than 2e-71 in the interval replay.
This is numerical structure, not an exact order-eight certificate.

## A negative control for a shared-stage estimator

The five stages have common abscissa except for the 2e-77
rounding discrepancy in stage 15. The adaptive fixture changes
only A[15,1] by -2e-77 to synchronize them exactly. Its estimator
direction is the five rationals with denominator 1e18 and
numerators

    -999722261312325018, 3280604518472961, 6710317840371263,
    -10268661046519206, 1000000000000000000

Their sum is exactly zero. Therefore this estimator is exactly
blind on every pure quadrature problem y'=g(t), for any step
size, whereas the primary formula has a nonzero relative
order-11 bush defect of approximately +1.5721e-5.
The rounded fixture direction has certified order-eight
homogeneous residual below 4.6e-20 and a nonzero order-nine chain
signal of magnitude 1.1164e-5. Neither the fixture nor its
near-null direction is claimed to be an exact embedded pair.

## Actual adaptive execution

We compare the same synchronized primary tableau using:
* the shared-stage direction, evaluated in a cancellation-free
  zero-sum form, with local-error controller exponent 1/9;
* step doubling, estimating the coarse-step error by
  (fine - coarse)/(1 - 2^-10), with exponent 1/11.
  Both controllers advance using the same coarse primary result.

Both start at h=1/8 on [0,1], use safety 0.9, factors restricted
to [0.2,5], and scale each local component by
tol*(1+max(abs(old),abs(candidate))). Actual local errors are
measured against the analytic flow from the actual preceding
numerical state. All accepted and rejected RHS calls are
counted, with first-stage reuse across the two trial paths and
on retries (47 calls per fresh doubled trial rather than 48).

There are 11 test mechanisms/parameter choices: the four scalar
fixtures from the fixed-work study, exponentially forced pure
quadrature, an oscillator, a fast scalar decay, and four
constant-coefficient forced equations y'=lambda*y+t^10 with
lambda = 1e-6, 1e-3, 0.1, 1. The last family probes the transition
from exactly blind quadrature to nonlinear/error-mechanism
visibility; it is one parameterized mechanism, not four
independent ODE families. The forced analytic local flow is
evaluated by its convergent exponential-integral series, avoiding
cancellation of inverse lambda powers.

The 474 runs include 132 configurations independently repeated
at 55 and 80 decimal digits. All 132 matched configurations
agreed in accepted/rejected/false-accept counts, RHS calls and
reported endpoint errors. The denser tolerance sweep uses
80 decimal digits. No binary64 behavior is implied.

The shared estimator accepts exactly three steps and spends
48 RHS calls on both pure quadrature tests, irrespective of
tolerance. Its scaled endpoint error plateaus at 7.45e-9 on
y'=t^10 and 1.28e-15 on y'=exp(t). At tolerance 1e-26 it
accepts all three steps despite oversized true local defects.
Step doubling reduces the endpoint errors to 2.17e-25 and
3.86e-26 respectively. Step doubling had zero true local-error
violations on every sampled accepted step (not a universal
guarantee).

The mixed test is not merely an exact-zero pathology. Maximum
true local error divided by the requested local scale among
accepted shared-estimator steps:

| lambda | max ratio | accepted violations (6 runs) |
|---:|---:|---:|
| 1e-6 | 320,520 | 75 |
| 1e-3 | 340.7 | 21 |
| 0.1 | 11.59 | 2 |
| 1 | 0.629 | 0 |

For the five nonquadrature controls (affine, decay32,
exponential, logistic, oscillator), the shared direction had
no local violations in the tested sweep and was substantially
cheaper at matched achieved endpoint-error thresholds.
For example, to obtain scaled global error at most 1e-16,
the smallest sampled RHS-call counts were:

| Problem | Shared | Step doubling |
|---|---:|---:|
| Affine | 204 | 468 |
| Decay32 | 1,325 | 2,489 |
| Exponential | 144 | 423 |
| Logistic | 110 | 327 |
| Oscillator | 144 | 423 |

These are minimum **sampled** work counts over the tolerance
sweep, not optimized or exactly matched tolerances. A controller
can be conservative without being universally dependable.
There is no contradiction between the fixed-work accuracy of
the primary tableau and the blindness of one nearly embedded
direction. The result distinguishes intrinsic accuracy,
availability of a cheap estimator, and estimator coverage
of the relevant elementary differentials.

Replay: `node certify.cjs Zhang10.txt`; `python adaptive.py`;
`python adaptive.py --extra`; `python summarize.py`.
The last command reads the two replay outputs if present, or
the compressed pinned observations otherwise. Requires mpmath.
No claim about the exact existence of the primary method or
an unrestricted stage lower bound is made.
