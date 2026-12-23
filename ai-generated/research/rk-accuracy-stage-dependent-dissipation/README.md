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

## Follow-up: an exact semidefinite characterization

The sector relaxation used for the upper bounds is in fact
exact over all dimensions when the implicit stage clocks
are distinct. In particular the worst-case gain does not
require arbitrarily large spatial dimension.

Let \(m\) be the number of implicit stages. Arrange the
\(2m\) spatial residual and auxiliary vectors as columns of
a real matrix. Their Gram matrix \(Z\) is positive
semidefinite. The quadratic forms \(D,E,S_i\) defined
above are now represented by real symmetric matrices.
Writing \(\langle M,Z\rangle=\operatorname{tr}(MZ)\),
the squared gain is precisely the optimum of
\[
 \begin{array}{ll}
 \text{maximize}&\langle E,Z\rangle\\
 \text{subject to}&Z\succeq0,\\
 &\langle D,Z\rangle=1,\\
 &\langle S_i,Z\rangle\ge0\quad(1\le i\le m).
 \end{array}
\tag{4}
\]
For any dissipative problem its residuals and errors give
a feasible point (after normalization), proving the upper
bound. Conversely, factor any feasible \(Z\) as a Gram
matrix of real vectors. The recurrence from the preceding
section defines the vectors \(\mathbf v_i\) and the sector
inequality holds. For each \(i\) choose a linear contraction
\(T_i\) taking \(\mathbf v_i\) to \(\mathbf u_i\):
if \(\mathbf v_i\ne0\), one choice is
\[
 T_i\coloneqq
 \frac{\mathbf u_i\mathbf v_i^\top}{\|\mathbf v_i\|^2};
\]
otherwise take zero. Replace \(T_i\) by
\((1-\epsilon)T_i\), where \(0<\epsilon<1\), then
recompute the triangular recurrence using
\(\mathbf u_i=(1-\epsilon)T_i\mathbf v_i\).
The resulting residual-to-output ratio approaches the
original Gram value as \(\epsilon\to0\).
Each strict contraction \(W_i=(1-\epsilon)T_i\)
is the Cayley transform of the dissipative matrix
\[
 J_i\coloneqq\frac1{h\gamma_i}(W_i-I)(W_i+I)^{-1}.
\]
For example, on vectors of the form
\(\mathbf y=(W_i+I)\mathbf w\), the dissipation inequality
follows from
\(h\gamma_i\langle\mathbf y,J_i\mathbf y\rangle
=\|W_i\mathbf w\|^2-\|\mathbf w\|^2\le0\).
The resolvent is \((I+W_i)/2\), giving exactly the
recomputed stage recurrence. At distinct clocks prescribe
these matrices by smooth convex interpolation of the
\(J_i\) (normalized squared Lagrange polynomials give
nonnegative weights summing to one). The linear ODE
\(\mathbf y'=J(t)\mathbf y\) with zero exact starting data
then realizes the ratio, with the stipulated residuals.
This proves equality of the suprema.

The feasible set in (4) is compact: normalization bounds
the residuals, and triangular propagation and the sector
inequalities successively bound every auxiliary vector.
Moreover there is a positive definite feasible Gram
matrix with strict sector inequalities (take the residuals
orthogonal with equal norms and auxiliary vectors mutually
orthogonal and sufficiently small, also orthogonal to the
residuals). Thus standard semidefinite duality gives the
same value by minimizing \(L\) subject to
\[
 LD-E-\sum_i\lambda_i S_i\succeq0,
 \qquad\lambda_i\ge0.
\]
The certificate used earlier is precisely a feasible point
of this dual, not a heuristic choice of norm.

A rank reduction makes the dimension bound explicit.
If an optimal Gram matrix has rank \(r\) with
\(r(r+1)/2>m+1\), write it as \(U U^\top\) with \(U\)
of full column rank. There is a nonzero real symmetric
\(r\)-by-\(r\) matrix \(B\) such that
\(U B U^\top\) has zero pairing with \(D\) and every
\(S_i\): this imposes at most \(m+1\) linear equations.
Both small signs of the perturbation
\(U(I+tB)U^\top\) preserve feasibility; hence optimality
forces the objective pairing with \(UBU^\top\) to be zero
as well. Move in a sign of \(t\) until \(I+tB\) becomes
singular while remaining positive semidefinite. The rank
decreases with no value loss. Repetition proves that an
optimal Gram matrix can be chosen with
\[
                 r(r+1)/2\le m+1.
\]
Consequently smooth linear dissipative problems in that
dimension approach the unrestricted gain. For up to seven
implicit stages, dimension three always suffices; for up
to four, dimension two suffices. This is an actual
dimension guarantee, not a numerical observation about
a solver's returned matrix. With repeated clocks the SDP
upper bound still applies, but the independent-clock
realization proof does not.

### Certified tight intervals and one additional vector gap

A numerical SDP provided candidate dual multipliers for
all seven cases where the scalar certificate failed.
Rounding these to rationals and checking strict positive
definiteness by exact elimination gives the following
**upper** bounds. The lower bounds come from the previously
certified rational phase witnesses, plus a new one with
phases equal at the repeated clock of Kvaerno(7,4,5).

| Method | RHS | Certified multidimensional gain interval |
|---|---|---|
| ARK436L2SA | reevaluated | [5.61830624, 5.61830625] |
| ARK437L2SA | reevaluated | [16.23396669, 16.23396670] |
| ARK437L2SA | deduced | [15.24666959, 15.24666960] |
| ARK548L2SA | reevaluated | [24.75915938, 24.75915939] |
| ARK548L2SA | deduced | [28.55170686, 28.55170687] |
| ARK548L2SAb | reevaluated | [6.12244725, 6.12244726] |
| Kvaerno(7,4,5) | deduced | [3.11948366, 3.12094166] |

The Kvaerno example strictly exceeds the scalar upper
bound 3.11136155, even with a common linear matrix at
the two equal clocks. Its upper bound uses the sector
relaxation, not equality of (4) at repeated clocks.
The other six gaps are now enclosed to width \(10^{-8}\).
In these cases a two-dimensional example is within
\(10^{-8}\) of the unrestricted supremum; this does not prove
that dimension two attains the exact supremum.

The supplement `verify_sdp.py` uses only rational arithmetic
to establish all seven bounds. Run it with the same pinned
source file as above:
```sh
python verify_sdp.py /tmp/arkode_butcher_dirk.def
```
The output is in `sdp_intervals.jsonl`, with dual coefficients
in `dual_certificates.json`. No numerical SDP solver is
needed to replay the proofs. Together with the 24 scalar
sharp certificates, this leaves just three named combinations
with the repeated-clock realizability gap not separately
tightened here. No new production ARKODE executions are
claimed.

## Repeated clocks: a separation criterion and complete enclosure of this sample

The restriction to distinct clocks can be removed in many
cases, including all repeated clocks in the 17 named
tableaux above. The distinction is between a common time
and a common **stage state**. Two stages at the same time
can have different exact stage states, allowing different
local dissipative behavior even for one smooth vector field.

Here is a sufficient, directly computable condition. Let
\(P\) be the clock-incidence matrix: its \(i\)-th row
indicates the distinct abscissa of stage \(i\).
If the rows of
\[
                  B\coloneqq(I+A)^{-1}AP
\]
are unequal for every pair of stages with the same
abscissa, then the semidefinite characterization (4) is
exact over smooth dissipative ODEs, with the same dimension
bound. It also holds when there are no repeated clocks
(the condition is then empty). An initial explicit stage
is included in this separation check but carries no
stage-solve residual. The matrix inverse exists because
the implicit diagonals are positive.

To prove the criterion, take any feasible Gram
factorization in dimension \(r\) and first shrink the
stage contractions as in the proof of (4). The resulting
stage errors \(\mathbf e_i\) and true slope differences
\(\boldsymbol\delta_i\) now satisfy
\[
 \langle\mathbf e_i,\boldsymbol\delta_i\rangle<0
\]
whenever the two vectors are not both zero. Indeed
the inner product is a positive multiple of
\(\|\mathbf u_i\|^2-\|\mathbf v_i\|^2\).
We take step size one in the construction; for a
different size rescale the right-hand side.

Choose a vector \(\mathbf a\) of forcing values at the
distinct clocks so that the scalar vector
\(\mathbf z=B\mathbf a\) separates all stages sharing a
clock. Such a choice exists because the excluded
\(\mathbf a\)'s lie in finitely many proper hyperplanes.
Define \(\mathbf k=P\mathbf a-\mathbf z\); then
\(\mathbf z=A\mathbf k\), and
\(k_i-k_j=-(z_i-z_j)\) at equal clocks.
Choose any unit vector \(\mathbf w\) in the existing
\(r\)-dimensional space. For a large positive scale \(M\),
prescribe exact stage states and exact slopes
\[
 \mathbf Y_i=M z_i\mathbf w,\qquad
 \mathbf f_i=M k_i\mathbf w.
\]
They satisfy the RK stage relations from zero starting
data. At each implicit stage also prescribe the
perturbed pair
\[
 (\widehat{\mathbf Y}_i,\widehat{\mathbf f}_i)
   =(\mathbf Y_i+\mathbf e_i,
     \mathbf f_i+\boldsymbol\delta_i).
\]
The within-stage differences retain their strict
dissipation inequality (duplicate identical pairs are
removed). For any cross-stage pair at the same time,
the leading term of the dissipativity inner product is
\[
                     -M^2(z_i-z_j)^2.
\]
All remaining terms have degree at most one in \(M\).
Since there are finitely many pairs, taking \(M\)
large makes every such inequality strict. No additional
spatial dimension is needed: the baseline lies along
the arbitrary existing vector \(\mathbf w\).

It remains to interpolate these finite values while
preserving dissipativity and smoothness. At a fixed clock,
write the prescribed state and slope pairs as
\((\mathbf y_j,\mathbf f_j)\), and use the transformed
data
\[
 \mathbf x_j=\mathbf y_j-\mathbf f_j,\qquad
 \mathbf t_j=\mathbf y_j+\mathbf f_j.
\]
Strict pairwise dissipation says exactly that
\(\|\mathbf t_j-\mathbf t_k\|<
\|\mathbf x_j-\mathbf x_k\|\) for distinct points.
Thus the finite map from the \(\mathbf x_j\)'s to the
\(\mathbf t_j\)'s is Lipschitz with constant \(q<1\).
By the Euclidean Kirszbraun extension theorem it extends
to a global \(q\)-Lipschitz map. A smooth strict contraction
\(T\) with the **same prescribed values** can be obtained
as follows. Convolve the extension with a smooth compactly
supported approximate identity; this preserves the
Lipschitz constant and makes the errors at the finitely
many input points arbitrarily small. Add smooth bump
corrections supported in disjoint balls about those
points to restore the exact values. The Lipschitz
constant of the sum of corrections tends to zero with
the errors, so the corrected map still has constant
less than one.

The map \(\mathbf x\mapsto(\mathbf x+T(\mathbf x))/2\)
is a global smooth diffeomorphism, by the contraction
mapping theorem and the inverse function theorem.
Define the slope at its image by
\[
 f\bigl((\mathbf x+T(\mathbf x))/2\bigr)
             =(T(\mathbf x)-\mathbf x)/2.
\]
This is smooth and dissipative: for two input points,
four times the dissipation inner product is
\(\|T(\mathbf x)-T(\mathbf x')\|^2
-\|\mathbf x-\mathbf x'\|^2\le0\).
The construction interpolates every prescribed
state/slope pair exactly. For a clock with a single pair
the same argument uses a constant extension. Interpolate
the resulting fields smoothly in time by nonnegative
weights summing to one, as before.

The resulting smooth field has precisely the stipulated
exact RK stages (uniqueness of each implicit stage
follows from dissipativity and the positive diagonal).
The perturbed stages satisfy the physical residual
relations and the desired output convention by their
construction. Letting the earlier contraction shrinkage
tend to zero now proves equality with (4). The proof also
realizes scalar endpoint suprema even when the signs
at repeated clocks differ, using scalar nonlinear
rather than scalar time-dependent linear examples.
No assertion is made for coincident rows of \(B\)
without a different construction.

### Exact check on the three repeated-clock tableaux

The supplement `verify_repeated.py` verifies the row
separation criterion over the rationals for Kvaerno(4,2,3),
Kvaerno(5,3,4), and Kvaerno(7,4,5). The prior universal
PSD certificates then certify the three previously open
scalar realizability cases without changing their upper
bounds. The gains are

| Method | RHS | Sharp scalar gain enclosure |
|---|---|---|
| Kvaerno(4,2,3) | reevaluated | [4.92207478, 4.92207479] |
| Kvaerno(5,3,4) | reevaluated | [3.13679099, 3.13679100] |
| Kvaerno(5,3,4) | deduced | [3.05141505, 3.05141506] |

The previously separated Kvaerno(7,4,5) deduced gap
now has interval **[3.12094165, 3.12094166]**, using
independent phases at the two repeated stages and the
nonlinear realization theorem. Its scalar supremum
is unchanged at approximately 3.11136155.

Thus all 34 named method/convention combinations in
this rational-source sample now have certified gain
enclosures of width \(10^{-8}\): 27 with sharp scalar
endpoint certificates and seven with strictly greater
vector gain. The proof of the latter gap is still exact;
no claim that the two-dimensional witnesses attain
the exact optimum is needed. The prior repeated-clock
linear constraints and results remain relevant for
the narrower time-dependent linear class.

```sh
python verify_repeated.py /tmp/arkode_butcher_dirk.def
```
The exact output is in `repeated_intervals.jsonl`.
