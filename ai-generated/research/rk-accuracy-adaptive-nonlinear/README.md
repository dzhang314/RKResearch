# Adaptive nonlinear dissipative ARKODE pilot

This follows the exact [stage-dependent residual gain study](../rk-accuracy-stage-dependent-dissipation/README.md)
with actual SUNDIALS 7.4.0 execution. The question is
whether implicit solve errors are negligible compared to
truncation and what deduced RHS saves at comparable error.
It is a targeted nonlinear sparse spatial pilot, not an
estimate across all ODE applications or a change to the
intrinsic tableau accuracy scorecard.

## Setup

The 24-component ODE has homogeneous zero boundary values,
time-varying diffusion \(d(t)=4(1+0.5\sin(13t))\),
upwind advection \(a(t)=a_0(1+0.4\cos(7t))\),
and componentwise damping
\(k(t)=k_0(1+0.25\cos(11t))\):
\[
 y_i'=d(t)(y_{i-1}-2y_i+y_{i+1})
       +a(t)(y_{i-1}-y_i)-k(t)y_i^3.
\]
Both \((a_0,k_0)=(0,1),(20,5)\) are dissipative
by the symmetric part of the tridiagonal linear operator
and the monotonicity of the cube. We use two initial
profiles (sine and Gaussian), integrate to time 0.5, and
vary the relative tolerances \(10^{-3},10^{-5}\)
(absolute tolerance 1/100 of the relative tolerance).
The methods are SDIRK-2-1-2, Cash(5,2,4), and SDIRK-5-4.
Both RHS conventions use nonlinear Newton iteration,
SPGMR(12), up to five restarts, analytic Jacobian action,
up to eight nonlinear iterations and nonlinear convergence
coefficient 0.1. The preconditioner is either absent
or the diagonal of the current Newton operator.
The initial proposed step is 0.1; ARKODE adapts and rejects.

At every accepted step, the native callback stores the
last complete bank of stage states and actual stage times.
We reconstruct the physical stage residuals using the
predecessor RHS convention actually supplied. A tight
same-stored-tableau tridiagonal Newton replay from the
same starting state estimates solve error separately
from time truncation. It uses the actual stored step and
stage times, not idealized source-decimal constants.
For the first, middle and last accepted steps of each run,
a tighter independent DOP853 flow (relative tolerance
2e-13, absolute 2e-15) provides an estimate of the local
truncation error. A separate full-interval DOP853 run
provides a global endpoint reference. These flow references
are numerical estimates, not rigorous error enclosures.

## Observations

All 96 runs finished, with 13,404 accepted steps, 13,660
attempts, 248 error-test failures and eight nonlinear
convergence failures. The reconstructed versus returned
outcome differs by at most \(4.22\times10^{-16}\) in absolute
Euclidean norm. Every observed same-tableau solve error
was below the previously certified source-coefficient
gain times the reconstructed residual norm, with minimum
slack about \(8.89\times10^{-12}\). This is a numerical
check at stored binary64 coefficients, not an exact
certificate for their tiny differences from source decimals.

| Method | RHS mode | Median run median of error/bound | Largest error/bound |
|---|---|---:|---:|
| SDIRK-2-1-2 | reevaluated | 0.0127 | 0.1632 |
| SDIRK-2-1-2 | deduced | 0.5182 | 0.6872 |
| Cash(5,2,4) | reevaluated | 0.0702 | 0.1906 |
| Cash(5,2,4) | deduced | 0.1376 | 0.5514 |
| SDIRK-5-4 | reevaluated | 0.0103 | 0.0721 |
| SDIRK-5-4 | deduced | 0.0375 | 0.3760 |

The sharp uniform bound is safe but can substantially
overstate ordinary observed amplification: the particularly
large SDIRK-5-4 worst-case gain is seldom approached here.

Restricting the local comparison to the sampled steps with
estimated truncation error above \(10^{-11}\), solve error
exceeded truncation error in 22/142 reevaluated cases and
44/142 deduced cases. This is a sample of accepted steps,
not a random distribution. Global endpoint errors can
change in either direction. At the same tolerance, the
median ratios of deduced to reevaluated RHS calls are
0.714, 0.673, 0.703 respectively; their median global
error ratios are 0.976, 1.219, 1.018. Cash in particular
has up to about 3.99 times larger endpoint error in this
panel. The matched-error comparison on the **two tested
tolerances only**, taking the cheapest run meeting each
target in each mode, gives 38 eligible paired comparisons
at global thresholds 1e-4, 1e-6, 1e-8; deduction saves RHS
calls in all 38. This does not show a universal work or
wall-clock advantage.

## Precision control

The independent MPFR replay uses gmpy2, tridiagonal
Newton solves and 24, 53, 113 and 200-bit precision.
It re-evaluates the residual and tightly solved reference
for 18 sampled accepted steps: first/middle/last for all
three methods and both RHS conventions in the stronger
advection-damping regime, Gaussian profile, relative
tolerance 1e-5 and preconditioning on.
The originally executed stages remain binary64 inputs;
this is a precision sweep of **diagnostics**, not a claim
of native ARKODE at all four precisions.

Relative to 200-bit recomputation, the median relative
deviations in residual norm and solve-error norm are
about 29.9 and 15.7 at 24 bits, versus
1.46e-9 and 1.25e-8 at 53 bits. The 113-bit and
200-bit results agree after conversion to binary64 in
all 18 samples. This confirms that low-precision
diagnostics can be dominated by arithmetic even when
the actual binary64 nonlinear solve error is real.

The full records are in `results.jsonl` and `mpfr.jsonl`.
Reproduce with the pinned [SUNDIALS v7.4.0 source](https://github.com/LLNL/sundials/tree/v7.4.0),
a binary64 build including ARKODE, serial vectors and
SPGMR, and Python with NumPy, SciPy and gmpy2:

```sh
SUNDIALS_PREFIX=/path/to/install ./reproduce.sh results.jsonl mpfr.jsonl
```

## Embedded estimators can miss solve error

The embedded estimator is a different output from the returned solution.
Write its weights as \(\widehat{\mathbf b}\). With stage slope
perturbations \(\mathbf q\) on the scalar linear test, the estimator
perturbation is \(h(\mathbf b-\widehat{\mathbf b})^T\mathbf q\).
In particular, for SDIRK-5-4 with deduced RHS, \(h=1\), and \(y'=0\),
the supplied slope perturbations are four times the physical
residuals (the diagonal is \(1/4\)). Define the residual rows
\[
 L=\tfrac1{24}(100,-98,750,-680,24),\qquad
 H=\tfrac1{24}(-18,-81,75,0,24).
\]
The returned solution changes by \(L\mathbf r\) and the estimator
changes by \(H\mathbf r\). Stage 4 alone gives exactly zero estimator
perturbation and a returned solution perturbation of \(-85r_4/3\).
The sharp gain subject to \(H\mathbf r=0\) is the norm of the
orthogonal projection of \(L\) onto \(\ker H\):
\[
 \sqrt{LL^T-\frac{(LH^T)^2}{HH^T}}
 =\sqrt{1873351/1454}\approx35.89446.
\]
The unrestricted gain **on this same zero-Jacobian test** is
\(\sqrt{14515/8}\approx42.59548\). This is a prescribed-residual
calculation, not a claim that a Newton solve on the zero RHS
actually produces such residuals. A separate two-stage
SDIRK-2-1-2 example on \(y'=-y\), in both RHS modes, gives
unit output error and identically zero estimator perturbation.
Both fixtures are replayed in exact rational arithmetic by
`verify_estimator_blindness.py`.

For any scalar linear test with fixed argument \(z\), if \(L,H\)
are the respective physical residual rows, the same projection
formula gives its sharp invisible gain, with value \(\|L\|_2\)
when \(H=0\). No scaling of the estimator alone can bound solve
error when that gain is nonzero.

### Accepted-step diagnostic of the same native panel

The optional `ESTIMATOR_TRACE` build records the actual embedded
weights, signed estimator vector (ARKodeGetEstLocalErrors), and
error weights (ARKodeGetErrWeights). All 96 runs reproduce the
13,404 accepted steps. Every returned error weight agrees with
the start-state tolerance formula, the reconstructed embedded
estimate agrees with the native one to weighted RMS error at most
3.33e-10, and every native weighted RMS estimate is at most one.
We compare vectors before taking norms, using the same step,
starting state, and production error weights, against the tightly
solved stored-tableau replay.

| Method | RHS mode | Steps with solve error >1e-7 (WRMS) | Estimator perturbation <10% of solve error | Median run median ratio |
|---|---|---:|---:|---:|
| SDIRK-2-1-2 | reevaluated | 5470 | 0 | 0.887 |
| SDIRK-2-1-2 | deduced | 5736 | 0 | 0.944 |
| Cash(5,2,4) | reevaluated | 700 | 559 | 0.0805 |
| Cash(5,2,4) | deduced | 700 | 7 | 0.315 |
| SDIRK-5-4 | reevaluated | 266 | 175 | 0.0730 |
| SDIRK-5-4 | deduced | 266 | 30 | 0.195 |

For SDIRK-5-4, the smallest recorded perturbation/output-error
ratio is about 3.53e-5 (reevaluated) and 0.00245 (deduced).
This is evidence of weak estimator sensitivity in real execution,
not just a possible nullspace. However, there are **zero**
counterfactual acceptance flips in these accepted-step traces:
the ideally solved weighted RMS estimate never exceeds one.
The largest actual outgoing solve error in the panel is 0.0133
in the controller's weighted RMS units. Thus the dramatic
worst-case gain does not translate into evidence of material
error-test failures here. Rejected attempts, and changed adaptive
trajectories following different decisions, are not assessed.

Reproduce the diagnostic with the same SUNDIALS build as above:

```sh
python verify_estimator_blindness.py
p="$SUNDIALS_PREFIX"
libdir=${SUNDIALS_LIBDIR:-"$p/lib"}
cc -O2 -DESTIMATOR_TRACE -I"$p/include" native.c -L"$libdir" \
  -Wl,-rpath,"$libdir" -lsundials_arkode -lsundials_nvecserial \
  -lsundials_sunlinsolspgmr -lsundials_core -lm -o /tmp/rk-estimator-native
OPENBLAS_NUM_THREADS=1 python estimator_panel.py /tmp/rk-estimator-native > estimator_results.jsonl
```

The numerical replay is a targeted adaptive-execution diagnostic,
not a new tableau-intrinsic accuracy measure.
