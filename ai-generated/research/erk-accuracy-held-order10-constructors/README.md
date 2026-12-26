# Held-out order-ten constructor comparison

A held-constructor extension of the existing high-order trajectory
benchmark, using David Zhang's 16-stage numerical-search formula
([2024 paper](https://link.springer.com/article/10.1007/s11075-024-01783-2)),
Stepanov's 15-stage formula and Hairer's 17-stage formula. The latter
two decimal tableaux are from the public rklib source. These are
independently constructed methods, not parameter variations of one
family. The decimal replay is not a formal certificate of order.

The three coefficient sources are pinned by `source-manifest.txt`.
`compare.cjs` generates the tree and four scalar test pilot, with
64- and 73-decimal fixed-point computations. It enumerates 1,842
principal order-11 trees and checks all lower orders numerically.
The largest lower-order relative defect at 73 decimals was below
6e-67. The three principal measures are:

| Method | Conventional L2 | Relative L2 | Relative maximum |
|---|---:|---:|---:|
| Zhang 16 | 1.42929e-6 | 4.37785 | 2.46805 |
| Stepanov 15 | 3.49662e-6 | 15.06037 | 8.52227 |
| Hairer 17 | 5.30198e-6 | 13.30723 | 8.88977 |

At equal RHS calls in the four scalar pilot fixtures, the preferred
method depends on the equation. Zhang's smaller norms do not
universally imply smaller endpoint errors.

## Application-suite transfer

No new smooth-model fixtures are needed to test this holdout.
`application.py` imports the 21 existing high-order trajectory
specifications (11 distinct model structures), their independent
analytic/Taylor references and serial Butcher-step simulator.
Only the shorter of each existing time horizon is used.
There are runs with 32 equal steps and two matched-call budgets (4,080
and 8,160), fixed-step, no FSAL savings or adaptive controller.
The reference is independently repeated at 200 and 264 bits,
with Taylor step and degree refinement; each observed successful
high-precision endpoint error is over 1e20 times the reference
disagreement. This is a numerical convergence check, not a
rigorous truncation enclosure.

For each method, compare 192-bit computation on the source decimal
tableau with 192-bit computation on the rounded tableau, and with
actual MPFR rounds at 24 and 53 bits on that stored tableau.
The three recorded errors are high-precision discretization,
stored-coefficient leakage, and arithmetic/RHS/time/initial-value
rounding relative to the same stored-tableau high-precision solve.
These are vector differences, not necessarily additive norms.
The 24/53 arithmetic uses MPFR with unrestricted exponents,
not hardware overflow/subnormal behavior.

High-precision winners (Zhang, Stepanov, Hairer respectively):
* equal 32 steps: 14, 4, 2 among 20 complete cases. Hairer failed
  the coarse Kaps k=96 case, so it is excluded from the ranking;
* 4,080 equal calls: 15, 5, 1 among all 21;
* 8,160 equal calls: 12, 4, 5 among all 21.

At 4,080 calls, actual 53-bit wins (ties divided equally) were
6.833, 7.333, 6.833; at 24 bits, 5, 9.5, 6.5. The high-precision
advantage does not survive as a uniform finite-precision ranking.

For a no-fit score prediction, compare pairwise log10 error ratios
with the principal norm ratio, multiplying the norm by the
stage count to the tenth power for equal call budgets. Weight
each model structure equally (variants share weight).
The zero-prediction-relative squared-error skill is:

| Budget | Conventional L2 | Relative L2 | Relative L-infinity |
|---|---:|---:|---:|
| Equal steps | 0.319 | 0.189 | 0.243 |
| 4,080 calls | 0.588 | 0.517 | 0.551 |
| 8,160 calls | 0.517 | 0.475 | 0.499 |

This is not PCA variance explained. The conventional score wins
here, contrary to the slight relative-L2 advantage in the earlier
order-five held-out panel. Only three constructors are represented,
so the result is a useful transfer counterexample, not evidence
for a universal normalization choice. The aggregated principal
norm does not capture method-specific linear superconvergence,
mechanism-dependent signed defects or finite precision.

Replay (from this directory):
`node compare.cjs Zhang10.txt rklib_fixed_steps.f90`,
`python application.py` (gmpy2, NumPy, SciPy, mpmath),
`python summarize.py`. The first command may be passed
`--tables` to reproduce the extracted decimal coefficients.
The pinned application results are in `applications.json`;
summarize reads the generated cases if all 21 are present,
otherwise the pinned archive. No fit is performed on these constructors.

### Structural elimination of elementary differentials

For an autonomous polynomial vector field of degree \(d\), a
rooted tree's elementary differential vanishes whenever some
vertex has more than \(d\) children. For a nonautonomous field
polynomial of degree \(d\) in the state, augment time as a
state variable with derivative one. Every nonleaf child then
has zero time component, so a vertex with more than \(d\)
nonleaf children also forces a zero elementary differential.
This supplies a necessary structural mask without measuring
or weighting individual ODE derivatives. For a constant
homogeneous linear field only the tall tree remains.

Of the 1,842 grade-11 trees, there are 451 with maximum
vertex degree at most two, 512 with at most one nonleaf
child per vertex, and 1,656 with at most two. Reuse the
same grade-11 coefficient evaluation and compute both
normalized norms on these subsets. For Kepler retain all
trees; for Euler top, Kaps, Lorenz, SIR, HIRES and Burgers
use the autonomous quadratic mask; for A3 and
Prothero–Robinson use the nonautonomous linear mask; for
forced Riccati use the nonautonomous quadratic mask. The
linear compartment cascade is excluded from this grade-11
norm comparison because Hairer's principal chain defect
is numerically zero (below \(2\cdot10^{-66}\) unscaled);
higher grades govern its actual errors.

The equally structure-weighted no-fit log-ratio skills,
on the *same* remaining models in each comparison, are:

| Budget | Conventional L2 all / mask | Unscaled L2 all / mask |
|---|---:|---:|
| Equal steps | .305 / .304 | .176 / .191 |
| 4,080 calls | .610 / .611 | .529 / .540 |
| 8,160 calls | .570 / .571 | .511 / .519 |

Both maximum norms were unchanged on these masks for
each of the three methods. The exact structural exclusion
of many trees therefore improves the unscaled Euclidean
score modestly, but does not reverse the advantage of
the conventional normalization here. In particular the
large reduction in the eligible tree set is not generally a proportional reduction in
error: a few remaining coefficients can dominate, and
linear superconvergence makes a grade-11-only score
inadequate. The constant-linear subcase needs its
higher-grade chain spectrum. Replay with
node compare.cjs --structure and python structure-norm-study.py.

## Why the compartment cascade needs more than one grade

For constant linear equations, only the tall-tree coefficients
of the stability polynomial \(R\) contribute to the local error.
The accumulated error is especially transparent after taking
the formal logarithm:
\[
  R(hL)^N=\exp\bigl(TL+N(\log R(hL)-hL)\bigr),
  \qquad T=Nh.
\]
All terms commute. For sufficiently small \(h\) this is an
analytic identity, and its first variation is the signed
sum of \(N h^k L^k e^{TL}\boldsymbol y_0\) multiplied by the
coefficients of \(\log R(z)-z\). Those coefficients depend
only on the tableau, whereas the vector factors depend on
the particular equation and step count.

The exact decimal-source chain coefficients (relative defects
\(k![z^k] R-1\)) give:

| Method | Grade 11 | Grade 12 | Grade 13 |
|---|---:|---:|---:|
| Zhang | -2.46805 | -9.81507 | 2.08401 |
| Stepanov | -8.52227 | -3.41101 | 50.12967 |
| Hairer | -9.52e-83 | -1598.48987 | 7458.67888 |

Hairer's grade-11 chain coefficient is essentially exact at
the precision of the stored decimal data, but its grade-12
defect is large. This explains why selecting only the principal
chain defect does not predict the observed finite-step
performance. In the 12-compartment cascade at 4,080 calls, the
observed errors are \(6.218\times10^{-28}\) for Zhang and
\(9.903\times10^{-28}\) for Hairer; at 8,160 calls the ordering
reverses (respectively \(6.043\times10^{-31}\) and
\(4.785\times10^{-31}\)).

The independent replay `chain-spectrum.py` computes the signed
logarithm coefficients over the rationals and applies the
first variation to the exact Poisson-compartment solution.
Across all 18 cascade trajectories, grades 11–12 alone predict
the error magnitude to within 15%; including grade 13 reduces
the largest relative discrepancy to about 1.01%, and grades
through 36 agree within \(10^{-8}\) relative. The signed terms
are added before taking the RMS norm. This is a numerical
application-specific explanation, not a new universal
tableau-only error norm, and no exact order claim about the
decimal coefficients is made.
