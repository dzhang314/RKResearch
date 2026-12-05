# Weighted direct-Butcher roundoff benchmark: actual ODE experiments

This is a numerical experiment, not a theorem or a universal floating-point error bound. The proposed benchmark on the scalar test problem starts at one. Let Y_i be its exact stage values, Q_i the direct-Butcher stage-value residual multipliers, and set

- g_i = 1 + |z| Σ_(j<i) |a_ij Y_j|;
- g_out = 1 + |z| Σ_j |b_j Y_j|;
- score(z) = g_out + Σ_i |Q_i(z)| g_i.

We compare the maximum score over the unit tangent disk |z+1|≤1. The peak stage magnitude on that disk is a separate diagnostic. The score is a sum of moduli of polynomials (products of moduli can be written as moduli of products), hence subharmonic; sampling the boundary estimates its maximum. The sampled maxima are not exact certified upper bounds. All chosen methods are stable over this disk: the Taylor polynomials of degrees one, two, four and six satisfy it. Indeed, in the shifted variable w=z+1 their coefficients are nonnegative alternating partial sums of exp(−1) divided by j!, and sum to one.

## Reproducible actual solves

Use 13 rational tableaux: standard Euler, Heun, midpoint, classical RK4 and three-eighths; order-two two-stage variants with a21 = a and b = (1−1/(2a),1/(2a)); and three instances of the order-five six-stage realization with the same alpha = 1/720 and different u. The latter construction is documented in the [realization theorem](../erk-five-six-stage-stability-polynomial-realization/README.md).

The three autonomous test systems are y' = −11y, (x',y') = (−6x−5y,5x−6y), and y' = −y/(1+y²). There are 64 deterministic randomly sampled dyadic initial states for each system, 32 steps at the exactly representable step size 1/8. The stage slopes and weighted sums are evaluated explicitly, in increasing tableau order, separately in NumPy float32 and float64; no deliberate perturbations are injected. All initial coordinates are exactly representable in both precisions. The same rational tableau, problem, starting state and steps are evaluated with mpmath at 75 digits. This isolates arithmetic and coefficient-rounding errors, not the nonlinear or linear truncation error of the discretization. Repeating at 100 digits changed no reported peak error; all entries agreed to within 1.1e−73 (only four numerically zero first-step medians differed).

For each trajectory measure Euclidean state error divided by the Euclidean norm of its initial state, and record first-step, maximum over all steps and final-step error. Report medians over 64 trajectories. The actual benchmark point for the linear decay is −11/8, and for the damped rotation −6/8 + 5i/8. The common disk is sampled at 60,001 equally spaced upper boundary angles and reflection symmetry supplies the lower half. Peak stage magnitudes and score values use float64. No fit to observed errors is used.

## Interpretation

The strongest contrast comes from identical T2 polynomials. In float32 the median peak linear-decay errors for a=0.01, 0.001, 0.000001 are about 3.06e−6, 3.06e−5 and 0.0346 for scores 399, 3999 and 3999999. For the last method, double precision still gives about 3.62e−11 error. On the order-five family, the scores for u=0.3,10,100 are approximately 11,197,2081 and the corresponding single-precision linear-decay errors are 3.9e−8, 8.7e−7 and 1.7e−5.

The Spearman correlations between disk score and median peak single-precision error across all 13 tableaux are approximately 0.923, 0.890 and 0.698 on the three systems, respectively. Among just the six regular reference tableaux (Euler, Heun, midpoint, RK4, three-eighths, ERK5 u=0.3), they are 0.486, 0.086 and −0.429. This deliberately heterogeneous, small sample detects orders-of-magnitude cancellation but does not establish a reliable ranking between already benign methods. The extreme case a=100 has peak scalar stage magnitude 199 and a modest score near 7.18; neither the scalar peak nor score alone predicts mathematical accuracy on nonlinear problems.

Run:
```sh
python3 -B experiment.py     # requires numpy, mpmath; writes results.json
python3 -B analyze.py        # requires scipy, numpy
MPLBACKEND=Agg python3 -B plot.py  # requires matplotlib; generates two PNGs
```

For the reference check, copy the script to a temporary directory, replace the mpmath precision 75 by 100, rerun, and compare the numerical JSON entries to tolerance 1e−60. The supplied JSON is the observed result from NumPy 2.3.5 and mpmath 1.3.0, not a cross-platform bit-for-bit requirement. Different floating-point arithmetic implementations and execution systems can change the results.
