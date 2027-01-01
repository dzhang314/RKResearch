# Joint stage, truncation and cancellation frontier

The previous [grid search](MIDPOINT-GRIDS.md) minimized cancellation
at each stage budget. That is not equivalent to minimizing total
numerical error. The principal-error profile of an order-p midpoint
extrapolation grid is a scalar multiple of that of every other
grid of the same order. This permits a particularly simple exact
three-objective trade-off calculation.

## Exact frontier

For p=2m and grid j, minimize simultaneously

* the stage count \(s=1+2\sum_i j_i\);
* the actual merged output norm \(B=\|\mathbf b\|_1\);
* the principal-error norm ratio \(r=(m!/\prod_i j_i)^2\).

The last objective is independent of the choice of norm or
normalization: the entire signed principal-error vector scales by r.
This is exactly equivalent to maximizing the integer product of
the grid indices. All objectives are computed in exact rational
arithmetic. The search includes every increasing positive integer
grid at most as wide as the order-matched Euler extrapolation
tableau. The frontier is complete **within that finite search
domain**.

| Order | Grids checked | Nondominated objective points |
|---:|---:|---:|
| 12 | 227 | 103 |
| 16 | 4,945 | 542 |
| 20 | 115,305 | 1,829 |

The search in `midpoint_joint_frontier.py` sweeps increasing cost
and, among equal cost, increasing norm and decreasing product.
A staircase of the maximum product available at each norm
threshold identifies every dominated point. A second independent
sweep over increasing norm, with a prefix-max Fenwick tree indexed
by cost, gives precisely the same objective points. The two smaller
exhaustive sets also pass direct pairwise domination checks.
The compressed JSON preserves a representative grid for each
nondominated objective point; equal objective tuples are not counted
multiple times.

## Comparing grids at matched work

For the same total interval and an evaluation budget W, use
\(N=\lfloor W/s\rfloor\) time steps. At sufficiently small
step size, the leading global truncation error scales as
\(r/N^p\) (the signed profile and its propagation along the exact
solution are common to the grids). It is not an exact global error
formula at finite step sizes. The budget here is four times
the largest allowed stage count, as in the previous experiment.

Four distinguished frontier points can be selected without tuning
a weighted combination of the objectives: the minimum B, the
minimum predicted truncation, the minimum B subject to no increase in
predicted truncation over the minimum-width baseline, and the
minimum predicted truncation subject to no increase in B over that
baseline. The third choice is particularly attractive.

| Order | Baseline B | Minimum-B grid with no predicted truncation penalty | B | Predicted truncation ratio to baseline |
|---:|---:|---|---:|---:|
| 12 | 25.137 | 2,3,4,5,7,12 | 5.638 | 0.662 |
| 16 | 114.577 | 2,3,4,5,6,7,11,22 | 5.146 | 0.718 |
| 20 | 536.194 | 2,3,4,5,6,7,8,11,17,32 | 5.081 | 0.752 |

These grids take four steps at the given budget, versus six
for the corresponding minimum-width method.

## Numerical replay

`midpoint_joint_probe.py` compares all five choices (including the
baseline) across 15 exact-solution controlled systems and four
binary significand precisions: 24, 53, 113 and 256. It retains the
eight earlier systems and adds seven controls: nonnormal Jordan
dynamics, Riccati dynamics, mass-conserving bilinear transfer,
an exponential state nonlinearity, nonautonomous quadratic growth,
a nonlinear pendulum separatrix, and affine oscillatory forcing.
These are controlled mechanisms, not a representative statistical
sample of all real applications; some have related scalar reductions.
The test uses direct sparse Butcher evaluation with coefficients rounded
to the working precision, unbounded floating-point exponent range,
and 512/1024-bit reference agreement checked against truncation error.
All 192 overlapping results from the previous test reproduce
exactly as stored, including the separated error components.

The 900 solves support the predicted truncation scaling remarkably
well: for 180 nonbaseline grid/system comparisons, the median
relative discrepancy between the predicted and measured
truncation *ratios* is 0.90%, and the maximum is 7.27%.
The comparison is conditional on these smooth short-interval
systems and step counts.

The no-truncation-penalty minimum-cancellation grids improve
total endpoint error over the minimum-width baseline in 160 of
180 paired grid/system/precision tests (8 worse, 12 tied at
recorded precision). At order 20 alone, 58 improve and 2 tie.

The extremes show why both quantities matter. At order 20 the
minimum-predicted-truncation grid has B approximately 9,756.
It reduces the leading truncation error by about 301 times, but
loses badly at all three lower precisions. Conversely, minimizing B
alone can cost over 51 times as much truncation error at this work
budget.

| Order-20 grid | B | Median total, 53 bits | Median total, 256 bits |
|---|---:|---:|---:|
| Minimum width | 536.194 | 1.46e-15 | 4.14e-53 |
| Minimum B | 2.203 | 5.22e-17 | 2.14e-51 |
| Minimum predicted truncation | 9755.760 | 2.26e-14 | 1.39e-55 |
| Minimum B without truncation penalty | 5.081 | 5.93e-17 | 3.15e-53 |
| Minimum truncation without B penalty | 347.169 | 6.15e-16 | 3.77e-55 |

This is an explicit, controlled example in which principled
truncation and cancellation measures give substantively different
directions of improvement. Neither should replace the other.
The search does not optimize stability regions, stage count over
unrestricted RK methods, ODE-specific cost, or implementations.

[Separate storage and arithmetic error channels](MIDPOINT-STORAGE.md)
are analyzed on the same 900 cases.
