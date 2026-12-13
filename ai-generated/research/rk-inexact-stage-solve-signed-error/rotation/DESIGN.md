# Locked comparison: signed prediction in a nested Poisson solve

This pilot varies **one** mechanism: consider a two-mode nonlinear oscillator
whose angular speed is read from a three-node discrete Poisson solve. There
is no arithmetic rounding. A pressure-like elliptic field changes a
conservative rotation, rather than a mass inverse acting on a diffusive
derivative. All parameter settings below are nested probes of this mechanism,
not new ODE census entries.

Let P = tridiag(-1,2,-1), a = (1,0,-1) and s = (1,2σ,1). For y in R²,
rotating counterclockwise by π/2 is denoted by J. Define w(t,y) =
(1+|y|²)/2 + βt. The forcing is

    q(t,y) = w(t,y) a + ((1+η y₂)/4) s.

Solve Pφ=q and set y' = (aᵀφ) J y, y(0)=(1,0). Since Pa=2a and
aᵀs=0, the exact readout is w. The exact flow preserves |y|=1 and
is rotation by h+βh²/2. The original dynamics are nonlinear away from
the unit circle. One zero-start Jacobi step uses φ=q/2, so its
readout is the same even when its three-component residual is nonzero.
The other solver always takes one zero-start CG iteration:
φ=q(qᵀq)/(qᵀPq), interpreted as zero if q=0. Classical RK4 and the 3/8 rule
each use four iterations, at the same fixed step. Jacobi is a fixed-linear
negative control, not assumed equal in cost to a CG step.

Freeze the Cartesian panel before evaluation: β ∈ {-1,0,1}, σ,η ∈
{-1,1}, and h ∈ {1/4,1/2,1}: 36 matched pairs. Compare endpoint Euclidean
error to the analytic flow. Report results both pooled and by step size;
do not retune the panel after seeing outcomes.

## Primary, falsifiable comparison

Let τ₅ denote the principal local truncation vector multiplied by h⁵,
calculated from degree-five Taylor coefficients of the exact-solve RK map
and the exact flow. Let δ₁ be the first-order response of the RK step to
changing its RHS from exact (ε=0) to CG-based (ε=1), calculated by tangent
propagation about the exact-solve stages. The signed prediction is
||τ₅+δ₁||. Its magnitude-only comparators, using exactly the same inputs,
are ||τ₅||+||δ₁|| and sqrt(||τ₅||²+||δ₁||²). Ties in prediction earn
half credit against a strict actual ranking. Exact equal actual squared
errors are excluded rather than called wins.

**Criterion.** On the frozen panel, signed prediction should yield more
correct method comparisons than *both* magnitude-only comparators. If it
does not, report that outcome. This is a directional comparison in one
mechanism, not an estimate of representative performance.

Also report: magnitude-only inner response alone, principal truncation
alone, and the mean absolute log-error-ratio discrepancy for all predictors
where defined. To diagnose a miss, report a second set of predictions
using exact truncation with δ₁; use full realized τ and δ only in the
decomposition diagnostic. Evaluate how often the signs of the cross terms
and the rankings change when the signed interaction is omitted. The full
realized signed sum is the observed error itself, not a predictor.

Use exact rational arithmetic for stages, coefficient calculus, and
tangent propagation. Certify true-flow ranking with a 38-term-degree Taylor
center and a uniform absolute integral remainder. Compare magnitude-only
norm sums with rationally enclosed square roots. No external data, new
model cataloguing, fitting, stage-count change or unverified statistical
inference.
