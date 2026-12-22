# Sharp residual amplification for dissipative SDIRK stage solves, with actual ARKODE checks

**Scope.** For a positive-diagonal SDIRK tableau, fixed dissipative
linear part, Euclidean norm and specified residual/output convention,
the smallest uniform one-step residual-to-output norm bound is a
one-variable polynomial-row maximum on the unit circle. An actual
SUNDIALS 7.4.0 ARKODE one-step study confirms the transfer formula,
including the implementation's stiffly accurate return branch.
This is not an unconditional accuracy score, a population estimate,
a new stage-count result, or a Lean certificate.

## Three output maps

Let \(J\) be a real matrix with
\((J+J^\top)/2\preceq-\mu I\), \(\mu\ge0\), and let
\(h>0\). The diagonal of the lower triangular RK matrix
\(A\) is the positive constant \(\gamma\).
Write
\[
 N\coloneqq A/\gamma-I,\quad
 R\coloneqq(I-h\gamma J)^{-1},\quad
 X\coloneqq R-I .
\]
The strictly lower triangular matrix \(N\) is nilpotent.
Let \(\mathbf d_i\) be the actual stage residual:
the computed stage state minus its defining equation using
the predecessor slopes actually supplied to the execution
and the true current slope \(J\widehat{\mathbf Y}_i\).

For a weighted-slope output recomputing the RHS at each
approximate stage, the one-step solve-error transfer is
\[
 \frac1\gamma\sum_{k=0}^{s-1}
   \mathbf b^\top\! N^k\otimes X^{k+1}.
\tag{1}
\]
For a weighted-slope output deducing each slope from the
stage equation, the transfer is
\[
 \frac1\gamma\sum_{k=0}^{s-1}
   \mathbf b^\top\! N^k\otimes RX^k .
\tag{2}
\]
For a return of the last stage with RHS reevaluation
(the stiffly accurate return branch here), the transfer is
instead
\[
 \sum_{k=0}^{s-1}\mathbf e_s^\top\! N^k\otimes RX^k .
\tag{3}
\]
This last distinction matters for an actual implementation:
identical exact RK step maps do not imply identical
inexact-stage error maps.

Indeed
\[
 (I-hA\otimes J)^{-1}
   =\sum_{k=0}^{s-1}N^k\otimes RX^k,
\]
by factoring out the common diagonal. With reevaluation the
stacked stage error is this inverse applied to the stacked
residual; weighting by \(h\mathbf b^\top\otimes J\)
gives (1), and extracting the last stage gives (3).
In deduced mode the stored slope is
\(J\widehat{\mathbf Y}_i+\mathbf d_i/(h\gamma)\).
Substitution into the stage equations, or solving directly
for the stored slope errors, gives (2). For a stiffly
accurate tableau the deduced weighted output and last-stage
return agree algebraically in this convention.

## Sharp uniform gain

Put \(a=h\gamma\mu\) and
\(T=2(1+a)R-I\). This is the Cayley transform
\((I+H)(I-H)^{-1}\) of the dissipative matrix
\(H=h\gamma(J+\mu I)/(1+a)\), so \(\|T\|_2\le1\).
For each output map, let \(q(t)\) be its scalar polynomial
row after the substitutions
\[
        R\longmapsto (1+t)/(2(1+a)),\qquad
        X\longmapsto (1+t)/(2(1+a))-1.
\]
The uniform bound on the stacked Euclidean residual is
\[
 \boxed{\displaystyle
  \|\mathbf e_{\rm out}\|_2
  \le \max_{|t|=1}\|q(t)\|_2
       \left(\sum_i\|\mathbf d_i\|_2^2\right)^{1/2}.}
\]
Apply the standard unitary dilation of the contraction
\(T\) to all polynomial entries of the row simultaneously;
the row operator is a compression of the corresponding
unitary polynomial row. The spectral theorem gives the
bound. Each phase other than \(-1\) is realized by an
appropriate real two-dimensional damped rotation
(the inverse Cayley transform), and phase \(-1\) is its
limit. Thus the constant cannot be reduced over this class
of spatial matrices and arbitrary residuals. No claim is
made that any particular solver generates a worst-case
residual. For real coefficients the squared row norm is a
polynomial in \(\cos\theta\), allowing exact real
algebraic maximization for rational coefficients.

For the ARKODE SDIRK-2-1-2 tableau \(A=(\begin{smallmatrix}1&0\\-1&1\end{smallmatrix})\),
\(\mathbf b=(1/2,1/2)^\top\), and \(\mu=0\),
the squared polynomial rows of (1) and (2) are
\((1-c)(7-3c)/16\) and \((1+c)(7-3c)/16\),
where \(c=\cos\theta\).
Their exact maxima give gains \(\sqrt5/2\)
and \(5/(4\sqrt3)\). An eigenvalue-only bound is not
valid for general nonnormal matrices, even dissipative ones.
For example, take \(h\gamma J=-I+(3/2)E_{12}\)
in dimension two. The first output row in (2) already has
norm \(\sqrt{70}/16\), whereas the full transfer norm
for \(h\gamma J=-I\) is \(\sqrt{13}/8\).
Both matrices have the same eigenvalues.

The independent numerical check in `verify_transfer.py`
uses 120 synthetic (not order-constrained) SDIRK arrays,
two transfer conventions and real dissipative matrices.
Direct block transfers matched polynomial rows to
\(2.50\times10^{-15}\) relative; constructed real
two-dimensional phase realizations matched scalar row norms
to \(4.66\times10^{-16}\) relative. These floating-point
checks are not the proof of the dilation inequality.

## Actual library execution

The C runner uses the unmodified published
[SUNDIALS v7.4.0 source](https://github.com/LLNL/sundials/tree/v7.4.0)
(tag object `979d905b05a107586fb499a10fe1ee2579fc391d`, peeled commit `8e17876d3b4d682b4098684b07a85b005a122f81`).
The library's
[stage processing and output implementation](https://github.com/LLNL/sundials/blob/v7.4.0/src/arkode/arkode_arkstep.c)
reevaluates or deduces the implicit RHS and, for stiffly
accurate tableaux, returns the last stage instead of a
weighted slope sum. We use that branch explicitly instead
of applying (1) to all returned values.

The 480 one-step runs use binary64 ARKODE, its two published
tableaux SDIRK-2-1-2 and Cash(5,2,4), SPGMR(12) with up to
five restarts, fixed steps, an exact user-supplied Jacobian
action, linear mode, relative solver tolerances
\(10^{-2},10^{-4},10^{-6},10^{-8},10^{-10}\) and absolute
tolerances one hundredth as large. The 64-point Dirichlet
upwind advection–diffusion operator has diffusion coefficient
1 and advection 0, 10 or 30 in grid units; the four step sizes
are .005, .03, .1 and .3. Two initial profiles are sampled
(a sinusoid and a Gaussian bump). These are parameter
variations of a single mechanism, not 480 distinct ODEs.
A stage postprocessing callback only records stage states;
it does not alter them. Actual accepted-step counts,
implicit RHS evaluations and GMRES iterations come from the
library. The residuals are reconstructed from recorded stage
values and the specified implementation recurrence, not
from an assumed stopping tolerance or internal residual
estimate. The reference is a direct tridiagonal solve at
each stage using the exact stored binary64 tableau
coefficients (reference arithmetic is binary64).

All 480 runs accepted one step. Relative to the initial
state norm, the largest observed discrepancy between
the returned and reconstructed output was \(5.71\times10^{-16}\);
the largest discrepancy between the predicted and observed
solve-error transfer was \(1.32\times10^{-15}\).
The computed unit-circle bound covered all cases, allowing
\(10^{-11}\) for finite-precision reference/output arithmetic.
For errors above \(10^{-10}\), the median bound/error ratios
were 2.88 and 3.15 (SDIRK-2-1-2, reevaluated/deduced), and
3.04 and 3.67 (Cash, reevaluated/deduced).
The implementation uses a uniform circle grid plus a
derivative allowance; it does not use outward-rounded
interval arithmetic. The theorem is an exact bound for
the mathematical transfer, not a certificate of every
floating-point operation.

At relative solve-error thresholds \(10^{-4},10^{-6},10^{-8}\),
we independently selected the least tested GMRES iterations
(then least RHS calls) attaining the threshold in each mode.
There were 66 paired eligible targets for SDIRK-2-1-2 and
68 for Cash. Deducing the RHS reduced its evaluation count
in every matched pair; GMRES iterations were fewer/equal/more
in 2/54/10 and 5/58/5 pairs, respectively. Thus the saved RHS
calls do not establish a wall-clock gain, and the linear
iteration cost is not uniformly reduced. This comparison is
at common error thresholds, not equal observed error,
and not full adaptive integration.

## Reproduction and next steps

Install the pinned library in a private prefix with ARKODE,
serial vectors and SPGMR enabled. Then run
`SUNDIALS_PREFIX=/path/to/install ./reproduce.sh`.
Optional argument: the path at which to save per-run JSON;
only the compact summary is tracked to avoid redundant
repository data. Python uses NumPy and SciPy. The checked
summary is in `summary.json`.

The \(\mu=0\) gain is problem-independent *after* choosing
an implementation and norm; the shifted version uses
problem information. Neither replaces the four absolute
stability geometry measures, truncation defect, or intrinsic
coefficient/arithmetic sensitivity. Future work should
compare solve-error budgets with truncation error and cost
on independent PDE spatial operators, nonlinear stages and
adaptive trajectories, including preconditioning. The
present test does not change a solver default or claim a
global ranking.
