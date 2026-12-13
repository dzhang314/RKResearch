# A stage-dependent linear solve can reverse a Runge–Kutta comparison

**Result.** On a single linear heat equation, classical RK4 and the 3/8 rule give the same result with exact stage derivatives or with a common fixed linear approximation to them. With one zero-start conjugate-gradient iteration per derivative evaluation, neither method always wins. At step size 2 the method closer to the exact-solve RK step is **farther** from the true solution in every nontied comparison.

## What the calculation isolates

Use the scaled three-interior-node finite-element heat equation \(M\mathbf y'=-K\mathbf y\), with zero Dirichlet boundaries and matrices
\[
 M\coloneqq\operatorname{tridiag}(1,4,1),\qquad
 K\coloneqq\operatorname{tridiag}(-1,2,-1),\qquad
 F\coloneqq-M^{-1}K. \tag{1}
\]
Both methods have stability polynomial \(\sum_{j=0}^4 z^j/j!\), hence give the same step for any common linear derivative operator. A fixed number of zero-start Jacobi sweeps gives such an operator. For a stage with derivative right-hand side \(\mathbf d=-K\mathbf Y_i\), one sweep gives \(\mathbf d/4\); the script checks equality in this control and in the exact-solve control.

A single CG iteration from zero instead computes
\[
 \widehat{\mathbf k}_i\coloneqq
 \frac{\mathbf d^\top\mathbf d}{\mathbf d^\top M\mathbf d}\,\mathbf d
 \quad(\mathbf d\ne\mathbf0),\qquad
 \widehat{\mathbf k}_i\coloneqq\mathbf0\quad(\mathbf d=\mathbf0). \tag{2}
\]
The quotient depends on the direction. This stage-dependent operation is not a fixed linear map, even though the ODE is linear. Each comparison uses the same initial state, one step of the same size, four derivative evaluations, and exactly four such inner iterations per tableau. Each stage evaluates both matrix products, both dot products and the scale even at zero. This controls the inner-solve work, not wall time or the number of additions in the tableau. The artificial exact checks are not part of the solve.

## What cancels

Let \(\mathbf u\) be the exact-solve RK value and \(\widehat{\mathbf u}\) the CG-based value. Separate the common truncation error from the perturbation caused by the inner solves:
\[
 \boldsymbol{\tau}\coloneqq\mathbf u-e^{hF}\mathbf y,\qquad
 \boldsymbol{\delta}\coloneqq\widehat{\mathbf u}-\mathbf u. \tag{3}
\]
For the inexact stage values set
\[
 \mathbf e_i\coloneqq M^{-1}(M\widehat{\mathbf k}_i+K\widehat{\mathbf Y}_i). \tag{4}
\]
Subtracting the two stage recursions gives the slope difference \(\mathbf e_i+hF\sum_{j<i}a_{ij}(\widehat{\mathbf k}_j-\mathbf k_j)\). Since \(A^4=0\), substitution gives exactly
\[
 \boldsymbol{\delta}=\sum_{m=0}^3 h^{m+1}
      \sum_i(\mathbf b^\top\! A^m)_i F^m\mathbf e_i . \tag{5}
\]
The first term is the direct output contribution. The other three give propagation through subsequent stages. Their **vector sum**, not the sum of their norms, is the isolated inner-solve error. A second cancellation can occur when this sum is combined with truncation:
\[
 \|\widehat{\mathbf u}-e^{hF}\mathbf y\|_2^2=
 \|\boldsymbol{\tau}\|_2^2+\|\boldsymbol{\delta}\|_2^2+
 2\boldsymbol{\tau}^\top\boldsymbol{\delta}. \tag{6}
\]
For \(h=2\), \(\mathbf y=(1,-1,0)^\top\), the common truncation norm is 0.88333014:

| Method | Direct norm | Propagated norm | Isolated norm | Cross term in (6) | Total norm |
|:--|--:|--:|--:|--:|--:|
| Classical RK4 | 0.17460346 | 0.18735213 | 0.14057545 | −0.20919730 | 0.76865876 |
| 3/8 | 0.16654976 | 0.17406197 | 0.07152357 | −0.09036337 | 0.83368122 |

The 3/8 rule more nearly reproduces the ideal RK computation. RK4 benefits more from cancellation against truncation.

## Scope and replay

Use all nonzero initial states from \(\{-1,0,1\}^3\), identifying sign and coordinate reversal. The equation and both algorithms commute with these transformations. There are nine representatives; they are not independent ODEs. Counts are (classical RK4 wins, 3/8 wins, ties), by smaller Euclidean error.

| Step | Isolated inner error | Total error against the flow |
|:--|:--|:--|
| 1/2 | (0, 8, 1) | (0, 8, 1) |
| 1 | (4, 4, 1) | (4, 4, 1) |
| 3/2 | (8, 0, 1) | (7, 1, 1) |
| 2 | (0, 8, 1) | (8, 0, 1) |

At **the same step size 1**, classical RK4 wins for \((0,1,0)^\top\) (0.061513 versus 0.070261); 3/8 wins for \((1,1,-1)^\top\) (0.103351 versus 0.105146 for classical). Neither the number of steps nor inner work explains the reversal.

All stage calculations use rational arithmetic. The two matrices share eigenvectors: the eigenvalues of \(-F\) are \((2-x)/(4+x)\) for \(x\in\{-\sqrt2,0,\sqrt2\}\). They are positive and less than \(4/3\). Thus the semigroup is contractive and the integral Taylor remainder through degree 36 has norm at most \(\|\mathbf y\|_1(4h/3)^{37}/37!\). The code checks each nontied comparison of squared total errors against twice this radius times the distance between the endpoints; exact ties have identical vectors. No ranking decision uses a floating-point display value.

Run `python3 -I -B -S pilot.py` or add `--rows` for all comparisons. This is a one-step mechanism test with a deliberately rough inner solve, not a calibrated production solver, not an order claim for the approximate dynamics, and not an argument that larger inner errors are desirable. A useful next comparison would vary the inner stopping rule on archived mass or Poisson solves at equal matrix-vector work, checking whether the **signed** propagated residual accounts for reversals that its norm misses.
