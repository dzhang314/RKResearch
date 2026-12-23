# Sharp residual gains with different dissipative stages

This extends the [common-Jacobian study](../rk-accuracy-arkode-dissipative-residual/README.md)
to stage-dependent dissipativity. We use the exact rational coefficients
written in the SUNDIALS v7.4.0 source (not their binary64
roundings) and the same physical residual and return conventions.
The experiment is an exact algebraic gain calculation, not a new
ARKODE execution, empirical scorecard, or Lean theorem.

## Results

The verifier reads the 17 named tableaux in the pinned source
whose coefficients are direct rational constants or quotients.
It skips more complicated C coefficient expressions; this is
not a complete census of SUNDIALS. Three pairs of source names
share the same transfer map. The initial explicit stage, when
present, has no stage-solve residual.

* 24 of 34 method/convention combinations have a certified sharp
  gain already approached by scalar time-dependent linear ODEs.
  For example, Cash(5,2,4) has gains 3.74556772–3.74556773
  (reevaluated) and 3.68889742–3.68889743 (deduced).
  SDIRK-2-1-2 has exact gains sqrt(5)/2 and 1 respectively.
* In six other cases **two-dimensional dissipative problems
  give a strictly larger gain than any scalar dissipative problem**.
  The following display rounds the exact scalar maximum and
  a proved achievable two-dimensional lower bound. These are
  not asserted to be the sharp multidimensional gains.

| Method | RHS execution | Scalar maximum | 2D lower bound |
|---|---|---:|---:|
| ARK436L2SA 6(3)4 | reevaluated | 5.28068 | 5.61830 |
| ARK437L2SA 7(3)4 | reevaluated | 14.19947 | 16.23396 |
| ARK437L2SA 7(3)4 | deduced | 12.44894 | 15.24666 |
| ARK548L2SA 8(4)5 | reevaluated | 21.57270 | 24.75915 |
| ARK548L2SA 8(4)5 | deduced | 24.12038 | 28.55170 |
| ARK548L2SAb 8(4)5 | reevaluated | 6.08114 | 6.12244 |

The exact interval endpoints are in `results.jsonl`. A failed
PSD certificate by itself is not a proof of a vector advantage;
only the six exact phase witnesses establish strict separation.
Repeated stage clocks also require care: a scalar time-dependent
linear construction cannot choose different slopes at the same
time. The verifier counts a scalar endpoint as approachable only
if the signs agree at every repeated clock. The remaining four
cases are not certified sharp.

## Proof

Let the positive diagonal entries of the implicit stages be
\(\gamma_i\). The previous-stage increments are those actually
provided to the execution. Let \(\mathbf p_i\) be the error
contribution from these increments, and \(\mathbf d_i\) the
physical residual at stage \(i\). Suppress an initial explicit
stage, whose error is zero for exact starting data. Write
\[
 \mathbf v_i\coloneqq\mathbf p_i+\mathbf d_i,
 \qquad \mathbf u_i\coloneqq 2\mathbf e_i-\mathbf v_i,
\]
where \(\mathbf e_i\) is the stage-state error. Dissipativity of
the right-hand side at each stage implies
\[
 \langle\mathbf e_i,\mathbf e_i-\mathbf v_i\rangle\le0,
 \qquad\|\mathbf u_i\|^2\le\|\mathbf v_i\|^2.
\]
Indeed \(\mathbf e_i-\mathbf v_i\) is the current true
increment difference times the positive diagonal entry.
The recurrence is linear in the residuals and auxiliary vectors:
\[
 \begin{aligned}
 \mathbf e_i&=(\mathbf v_i+\mathbf u_i)/2,\\
 \mathbf s_i&=(\mathbf e_i-\mathbf v_i)/\gamma_i
      &&\text{(reevaluated)},\\
 \mathbf s_i&=(\mathbf e_i-\mathbf p_i)/\gamma_i
      &&\text{(deduced)},\\
 \mathbf p_i&=\sum_{j<i} a_{ij}\mathbf s_j.
 \end{aligned}
\]
The output error is \(\mathbf e_s\) for the stiffly accurate
last-stage return; otherwise it is \(\sum b_i\mathbf s_i\).
All amplification factors use the stacked Euclidean norm of the
physical residuals, and zero mean dissipation margin.

### Scalar maximum

In dimension one the sector inequality permits
\(u_i=t_i v_i\) with \(t_i\in[-1,1]\), including
\(v_i=0\). Substituting these equations into the triangular
recurrence gives an output row in the residuals. Each entry
is multiaffine in the \(t_i\), because chronological paths
never revisit a stage. Its Euclidean norm is convex in
each coordinate separately, so its maximum on the cube
is attained at a vertex. No numerical optimization is needed
to obtain the exact scalar upper bound. A compatible vertex
is approached by smooth scalar time-dependent damping:
use zero damping for a plus sign and arbitrarily large
damping for a minus sign, interpolating nonnegative damping
between distinct clocks. Hence the scalar maximum is sharp
when a maximizing vertex satisfies the repeated-clock check.

### Universal positive-semidefinite certificate

Use formal scalar coordinates consisting of all residuals
and all auxiliary vectors, with one coordinate for each stage.
In these coordinates let \(D\) denote the quadratic form
of squared residual norm, \(E\) the square of the output row,
and \(S_i=v_i^2-u_i^2\). Suppose that a scalar endpoint has
squared gain \(L\). If nonnegative rational numbers
\(\lambda_i\) satisfy
\[
                  LD-E-\sum_i\lambda_i S_i\succeq0,
\]
then summing this inequality over the spatial coordinates
bounds the gain in every dimension and for nonlinear,
stage-dependent dissipative right-hand sides. The certificate
is independent of any Jacobian commutation assumption.

To find the multipliers, set residuals parallel to the
maximizing scalar output row and require that the quadratic
form annihilate the resulting endpoint vector. Back substitution
in the auxiliary coordinates imposes stationarity; free
multipliers when one coordinate is zero use a fixed trial
value. The remaining checks are exact: nonnegative
multipliers, the kernel equations, and PSD by symmetric
elimination, with a zero pivot accepted only when its
remaining row is zero. The method is sufficient, not a
guarantee that every sharp scalar candidate will certify.

### Vector counterexamples by rational phases

Identify a real two-dimensional state with a complex scalar.
Take \(u_i=z_i v_i\) for complex unit phases. The corresponding
resolvent is \((1+z_i)/2\), which is realized by a real
skew-symmetric linear matrix using the inverse Cayley
transform; phase minus one is approached in the limit.
Distinct clocks allow independently prescribed skew
frequencies and smooth interpolation of them in time.
The row norm is attainable by an appropriately aligned
complex residual vector. Rational values of
\(t=\tan(\theta/2)\) parameterize
\(z=((1-t^2)+2it)/(1+t^2)\).
The six exact witnesses in the verifier use this parametrization
and Gaussian-rational arithmetic. In every case the rational
squared gain exceeds the squared gain of every scalar
endpoint, strictly. Numerical phase search was used only
to discover witnesses, not to verify the inequalities.

This distinction shows why even the sharp scalar dissipative
test is not always sufficient for an implementation-conditioned
accuracy measure. It does not establish how frequently the
worst-case residuals arise in actual solves.

## Reproduction

Run with Python 3 (standard library only), using the pinned
source from the [SUNDIALS release](https://github.com/LLNL/sundials/blob/v7.4.0/src/arkode/arkode_butcher_dirk.def):
```sh
curl -fsSL https://raw.githubusercontent.com/LLNL/sundials/v7.4.0/src/arkode/arkode_butcher_dirk.def -o /tmp/arkode_butcher_dirk.def
python verify.py /tmp/arkode_butcher_dirk.def
```
The source SHA-256, the number of exact sharp certificates,
and all six strict vector inequalities are checked.
