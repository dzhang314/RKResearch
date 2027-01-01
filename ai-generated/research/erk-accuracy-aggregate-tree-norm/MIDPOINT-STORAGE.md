# Coefficient storage versus arithmetic roundoff

The [joint midpoint frontier](MIDPOINT-JOINT-FRONTIER.md) tests
truncation against combined finite-precision error. We separate the
latter into two channels without any stochastic assumptions.

For a specified binary precision, let \((\widehat A,\widehat{\mathbf b})\)
be the componentwise rounded tableau. Its abscissae are defined by
the row sums, as in the original method. Compute three trajectories
at the same step size: the intended tableau at high precision, the
rounded tableau at high precision, and the rounded tableau at the
working precision. The differences between successive trajectories
measure coefficient storage error and arithmetic error, respectively.
The sum of the two vector differences is the total perturbation;
the norms need not add.

## A deterministic bound

For the modified-midpoint family, let K be the sum of absolute
branch weights and B the actual merged output norm. Suppose
each coefficient is perturbed by at most its absolute value times u.
For an autonomous right-hand side bounded by F on the stages of
both methods and Lipschitz in the state with constant L, consider
one step from the same initial value. Write \(\rho=|h|L\).

Since branch rows are nonnegative and sum to at most one,
the coefficient perturbation injects at most \(u|h|F\) into
each stage equation. Apply the [uniform perturbation bound](MIDPOINT-AMPLIFICATION.md)
to the original stage equations, treating those injections as
additive residuals (they may depend on the perturbed stages).
The output perturbation arising from the stages is at most
\(u|h|F K(e^\rho-1)\). The direct effect of the output-weight
perturbation is at most \(u|h|F B\). Thus

\[
 \|\widehat y_{n+1}-y_{n+1}\|
 \le u|h|F\{B+K(e^\rho-1)\}
 \le u|h|F K e^\rho.
\]

The result also applies to autonomous augmentation of a
nonautonomous system, with F and L interpreted in the augmented
state norm and abscissae recomputed from the perturbed coefficients.
It is a bound for exact execution of the perturbed tableau, not
a bound on arithmetic errors. In particular K tending to one
gives a uniform relative coefficient-perturbation bound at arbitrary
order. The factor B cannot be omitted from a worst-case direct
coefficient error estimate: on a constant vector field, choosing
output perturbations all in the same sign direction with magnitude
u times the respective absolute weights attains \(u|h|F B\).
Actual rounding errors need not have those signs.

## Exact leakage measurements and controlled experiments

All 900 grid/problem/precision cases from the joint frontier are
replayed with the rounded tableau also executed at 512 and 1024
bits. The two references agree relative to the separated errors.
The actual working-precision combined errors reproduce the previous
data exactly. For every one of the 60 stored tableaux, the first
four grades of the normalized order-condition residuals are computed
as exact rational numbers from the literal coefficients.

The simplest storage-error predictor is the first-order defect

\[
 \left|\sum_i \widehat b_i-1\right|.
\]

No higher-grade measure improves this in the present panel:
even the maximum normalized residual through grade four weighted
by the corresponding powers of the step size selects grade one
in all 60 cases. This is not a theorem that higher-grade leakage
is always negligible.

For each fixed order, precision and ODE, compare all ten pairs
of the five selected grids. The reported no-fit log-ratio R² is
one minus the squared error between observed and predicted
logarithmic error ratios divided by the sum of squared observed
logarithmic ratios. Rank agreement counts a tied prediction
as half a win and excludes tied outcomes. This is a relative
prediction diagnostic, not variance explained by a population PCA.

| Storage-error predictor | Order 12 R² | Order 16 R² | Order 20 R² |
|---|---:|---:|---:|
| Output L1 norm B | 0.799 | 0.892 | 0.890 |
| Output L2 norm | 0.821 | 0.892 | 0.879 |
| Actual output-weight rounding L1 | 0.887 | 0.895 | 0.891 |
| Absolute first-order defect | 0.995 | 0.988 | 0.995 |

First-order leakage has 99.5%, 98.3% and 99.5% rank agreement,
respectively, with 600 comparisons per order. The arithmetic-only
error is much less predictable by any of these scores.
For B, its no-fit R² is −0.446, 0.291, and 0.551, respectively.
The storage error exceeds the arithmetic error in only 380 of the
900 cases; both channels matter. For combined finite-precision
error, B gives R² 0.141, 0.703, and 0.786, while first-order
leakage gives −0.393, 0.579, and 0.739.

These results provide a useful controlled separation between a
format-independent worst-case cancellation measure and a
specific-format deterministic leakage measure. They do not show
that either is sufficient to predict arithmetic error, or generalize
to all RK constructors, ODE applications or arithmetic implementations.
The data include the same methods and problems across precisions,
not 900 independent systems. Reproduction:
`midpoint_storage_probe.py` and `midpoint_storage_analysis.py`.

[Anchored storage correction](MIDPOINT-ANCHORED.md) removes the first
residual and tests the remaining error channels on this panel.
