# MPFR precision sweep over 17 distinct ODE models

This extends the [earlier roundoff benchmark](../erk-roundoff-benchmark-experiments/README.md) without changing its 13 tableaux or fixed unit tangent-disk score. It compares actual low-precision integrations with the same rational tableau at high precision, **not** with the exact continuous solution. Thus the measured errors quantify arithmetic and coefficient-rounding effects, not truncation errors.

## Design

- MPFR 4.2.2 via gmpy2 2.3.2. Binary significand precisions: 4, 6, 8, 11, 16, 24, 32, 40, 53, 80, and 113 bits; rounding to nearest. These imitate precision alone, **not** complete FP8, bfloat16, IEEE half, or other storage formats: MPFR's exponent range is much wider.
- 17 ODE models, 16 deterministic dyadic starting states each (some repeats), 64–256 steps each. The step size and initial values are exactly representable even at four bits. Problem constants are integers or dyadic rationals except the Lorenz coefficient 8/3, whose precision-specific rounding is included.
- Direct Butcher-form evaluation using explicit loops, no reassociation or fused operations chosen by the algorithm. A 192-bit reference and tested precisions use the same formulas. An independent check of all 3,536 reference trajectories at 256 bits found maximum normalized state difference 1.937458e−50, much smaller than the reported errors.
- Relative state error is Euclidean difference divided by the norm of the initial state. Compute each trajectory's maximum state error over its steps; take medians across its 16 starts. The JSON also records first, final, and 90th-percentile peak errors.
- The experiment counts a reference or tested trajectory as a numerical runaway if a state crosses 2³⁰, a stage or slope crosses 2⁶⁰, or a nonfinite value occurs. No reference or numerical trajectory met those thresholds in this run. This does not mean even the low-precision results are accurate: at four bits the median peak error exceeded 0.1 in 183 of 221 method/system cells. Tests with right-half-plane or imaginary-axis spectra need not be contained in every tableau's absolute-stability region; they intentionally assess a broader class than the common disk.

The actual equations and step sizes are in sweep.py. The models are linear decay, damped rotation, harmonic oscillator, nonnormal linear transient, stiff separated modes, linear growth, logistic growth, rational nonlinear decay, pendulum, Duffing, van der Pol, Lotka–Volterra, Brusselator, Robertson-type kinetics (power-of-two rate constants rather than the standard decimal Robertson parameters), Lorenz, forced oscillator with time augmented as a state, and Kepler.

## Results and interpretation

Total tested low-precision trajectories: 13 × 17 × 16 × 11 = 38,896. In addition there are 3,536 high-precision reference trajectories and 3,536 independent 256-bit reference checks.

The results show approximately proportional growth in actual roundoff for the contrived high-cancellation families once there are enough bits to resolve the cancellations. At 4–16 bits those families can saturate at order-one relative errors, while all computed values stay finite.

For each precision and system we compute Spearman rank correlation between the 13 fixed disk scores and the measured median peak errors, then summarize their median and interquartile range across systems. The regular-method subgroup consists of six tableaux (Euler, Heun, midpoint, classical RK4, three-eighths, and ERK5 u=0.3). At 24 bits the median rank correlation is 0.703 across all methods but 0.086 within the regular subgroup; at 53 bits the corresponding medians are about 0.753 and 0.086. The correlation is appreciably weaker and sometimes negative at low precision. This is a descriptive test set, not a statistical sample of all possible ODEs.

The current score catches pathological cancellations but does not consistently rank benign methods. It should not be conflated with a bound on truncation accuracy or a universal floating-point forward-error estimate.

## Reproduce

Install Python dependencies gmpy2, numpy, mpmath, scipy and matplotlib. The previous experiment module is loaded from the sibling directory by default.

```sh
python3 -B sweep.py             # writes sweep-results.json, entire MPFR sweep
python3 -B reference_check.py   # independent 192/256-bit reference tests
python3 -B analyze.py
MPLBACKEND=Agg python3 -B plot.py
```

The compact committed sweep-results.json.gz is the observed JSON (compressed without metadata timestamps); analyze.py and plot.py read it if an uncompressed local rerun is absent. No generated PNG is stored in Git. Individual floating-point results may differ with execution implementation and library versions.
