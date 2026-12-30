# Coherent RHS sample bias versus independent stage perturbations

Status: written elementary identity and exact rational regression (210 checks); not a new intrinsic score, Lean theorem, or independent ODE census entry.

For the scalar test equation \(y'=\lambda y\), perturb the computed slope at stage \(i\) additively by \(\delta_i\), with that same perturbed slope used consistently in all subsequent stages and the output. Put \(z=h\lambda\). Subtracting the two stage equations gives the exact endpoint perturbation
\[
h\,g(z)\boldsymbol\delta,\qquad g(z)\coloneqq\mathbf b^\top\!(I-zA)^{-1}.
\]
For ERK the inverse is a finite geometric sum; the argument also applies to implicit methods when the inverse exists. This perturbation is distinct from the stage-state and output arithmetic residuals discussed in the [three-path analysis](README.md). In exact arithmetic a centered rewriting of each stage sum cannot change this transfer if it computes the same biased slopes: expanding the centered sum recovers the original stage equation. This property does not assert equality of the two implementations in finite precision.

For a consistent method, \(\mathbf c=A\mathbf1\) and \(R(z)=1+z g(z)\mathbf1\). Consequently
\[
g(z)\mathbf1=\frac{R(z)-1}{z},\qquad
g(z)\mathbf c=\frac{R(z)-1-z}{z^2}.
\]
The values at zero are obtained by continuity. All tableaux with the same stability function have exactly the same response to a constant or affine-in-clock additive RHS bias, at every admissible \(z\), not merely to leading order. Such tests cannot distinguish these tableaux.

For a bias proportional to \(c_i^m\), the response is \(g(z)\mathbf c^{\odot m}\). At order \(p\) the corresponding caterpillar order conditions give
\[
[z^k]g(z)\mathbf c^{\odot m}=\frac{m!}{(k+m+1)!},
\qquad k+m\le p-1.
\]
Indeed the tree with a bush of \(m\) leaves followed by \(k\) extensions has factorial \((k+m+1)!/m!\). These coefficients agree with those of \(\int_0^1 e^{z(1-t)}t^m\,dt\). For a physical-time Taylor forcing mode \((hc_i)^m\), differences between two order-\(p\) methods enter the endpoint only at order \(h^{p+1}\) or higher, for fixed \(\lambda\). This is not a uniform stiff-limit statement.

## Exact negative control

At \(z=-5/2\), classical RK4 and the 3/8 rule share their stability polynomial and have the following gains (the common factor \(h\) is omitted):

| Bias profile or gain | Classical RK4 | 3/8 rule |
|---|---:|---:|
| Constant | 9/64 | 9/64 |
| Linear in clock | 11/32 | 11/32 |
| Quadratic in clock | 49/192 | 61/288 |
| Squared worst-case gain on unit Euclidean, zero-mean stage bias | 17977/49152 | 10339/16384 |

The last row is \(\|g(I-\mathbf1\mathbf1^\top/s)\|_2^2\). Its square roots are approximately 0.604767 and 0.794382. Thus the same pair of tableaux ties for coherent constant and affine bias, favors the 3/8 rule for quadratic-clock bias, and favors classical RK4 for the normalized zero-mean stage bias. The latter normalization defines a specified perturbation model, not an intrinsic ranking for all RHS errors.

The accompanying [exact replay](rhs-bias-check.py) computes the transfer by nilpotent matrix powers, independently computes the actual biased stage equations both with and without centering, and checks the order-four moments. It uses five rational values of \(z\), two step sizes, and four bias profiles per method; all 210 rational identities pass. The result is a regression against conflating RHS approximation errors with arithmetic errors in a method scorecard. For context on implementation-dependent residuals see [Ketcheson, Lóczi and Parsani](https://doi.org/10.1137/130936245).

No additional scalar score is recommended without evidence about residual profiles in actual computations.

## Spatial negative control

Let \(S\) shift a vector one cell downstream on a finite nonperiodic
upwind grid. At Courant number \(\nu\), its homogeneous step matrix
argument is \(Z=\nu(S-I)\). Consider the same quadratic-in-clock
RHS sample bias, \(\delta_i=c_i^2\mathbf e_1\), in the inflow cell.

The normalized endpoint perturbation is \(H_2(Z)\mathbf e_1\), where
\(H_2(z)=g(z)\mathbf c^{\odot2}\). Since \(S\) is nilpotent,
the perturbation at cell \(k+1\) is exactly
\(\nu^k H_2^{(k)}(-\nu)/k!\).
All eigenvalues of \(Z\) are \(-\nu\); the downstream components
therefore contain information inaccessible to the scalar eigenvalue
response alone.

At \(\nu=2\), the first three cells give:

| Cell | Classical RK4 | 3/8 rule |
|---|---:|---:|
| 1 | 1/4 | 2/9 |
| 2 | 0 | 1/18 |
| 3 | 1/12 | 1/18 |

Their homogeneous operators \(R(Z)\) coincide. Classical RK4 cancels
the bias exactly at the second cell, but transmits a larger bias
to the third. The ranking depends on the observation location, even
with the same prescribed physical perturbation. The exact semidiscrete
response to the corresponding *true forcing*, not an error, at cell two
is \((1-5e^{-2})/4\approx0.080831\); the 3/8 rule is closer to that
response. Perturbation suppression and forcing fidelity are distinct.

The replay additionally checks 202 exact rational spatial identities:
independent stage substitution versus the polynomial derivative formula,
five Courant numbers, four grid lengths and four polynomial forcing
degrees, including the constant/affine tie. This is one structural
calibration, not a universal statement about grid stability or a new
intrinsic accuracy score.

## Time-dependent damping: an exact tracking obstruction

For an integer \(m\ge2\), consider the scalar
tracking equation
\[
y'=\lambda(t)(y-t^m)+mt^{m-1},\qquad y(0)=0.
\]
The exact solution is \(t^m\), for every smooth strictly negative
\(\lambda\). Set \(\Lambda\coloneqq\operatorname{diag}(h\lambda(hc_i))\)
and \(\mathbf d\coloneqq m A\mathbf c^{\odot(m-1)}-\mathbf c^{\odot m}\).
For a method of order at least \(m\), substitution into the stage equations,
using the order-\(m\) quadrature condition, gives the exact endpoint error
\[
y_1-h^m=h^m\mathbf b^\top\!\Lambda(I-A\Lambda)^{-1}\mathbf d.
\]

**Proposition.** No finite-stage explicit RK tableau, of any order,
tracks this solution exactly for every smooth strictly negative
damping function. Repeated abscissae are allowed.

Fix the unit step. Treat the samples of \(\lambda\) at the distinct
abscissae as independent variables. By explicitness, the endpoint
error is a polynomial in those variables of degree at most the
number of stages. At the auxiliary assignment
\(\lambda(c_i)=m/c_i\) when \(c_i\ne0\), and zero when \(c_i=0\),
the RHS at numerical state zero vanishes at every sampled clock.
All stages and the endpoint then stay zero, so the error is \(-1\).
The polynomial is therefore not identically zero.

Every tuple of strictly negative samples can be realized by a
smooth strictly negative polynomial
\(\lambda(t)=-\sum_i a_i\ell_i(t)^2\), where \(a_i>0\) and the
\(\ell_i\) are cardinal polynomials at the distinct abscissae.
They sum to one. A nonzero polynomial in the samples cannot vanish
on any open box of strictly negative samples. For a consistent
tableau the box can be taken around a sufficiently small negative
constant damping, where the homogeneous amplification is strictly
less than one in absolute value; continuity preserves that inequality
in a sufficiently small box. Thus tracking can fail even with a
contractive homogeneous step. The auxiliary assignment above is
used only to prove nonidentity, not as the actual damping counterexample.

For diagnostics, expanding the earlier inverse makes each increasing
path \(i_0<\cdots<i_r\) contribute the monomial in the sampled
diagonal entries with coefficient
\[
b_{i_r}a_{i_r i_{r-1}}\cdots a_{i_1 i_0}d_{i_0}.
\]
Coefficients of paths involving the same abscissae are added.
This remains useful even though it is not needed for the obstruction.
The theorem concerns universal exact tracking, not a bound on
convergence order for a fixed ODE.

**Implicit extension.** For a DIRK tableau, put
\(D=\operatorname{diag}(\lambda(c_i))\) at unit step. The stage
slopes satisfy
\[
(I-DA)\mathbf K=m\mathbf c^{\odot(m-1)}-D\mathbf c^{\odot m}.
\]
If tracking is exact for all negative samples where the matrix is
invertible, the numerator of the rational endpoint error vanishes
identically: the matrix is invertible in a neighborhood of zero.
At the auxiliary assignment its RHS is zero. Consequently the
numerator is \(-\det(I-DA)\) there, so the determinant must vanish.
Lower triangularity therefore requires at least one nonzero
abscissa satisfying \(c_i=m a_{ii}\). Universal tracking of each
degree \(m=2,\ldots,q\) requires at least \(q-1\) distinct nonzero-diagonal
stages, since each qualifying stage can serve only one degree.
In strict SDIRK with all abscissae in \([0,1]\), the common diagonal
must be positive and at most \(1/q\) for such universal tracking.
These are necessary, not sufficient, conditions.

For a small comparison with constant-operator weak stage order,
take \(a_{21}=1/2\), \(a_{31}=1\), all other entries zero, and
\(\mathbf b^\top=(-1/2,2,-1/2)\). This is an order-two tableau;
\(\mathbf d=(0,-1/4,-1)^\top\) for \(m=2\).
Here \(A\mathbf d=0\) and \(\mathbf b^\top\!\mathbf d=0\), so
quadratic tracking is exact for all constant damping. For
\(\lambda(t)=-1-t\) and \(h=1\), the same method gives \(3/4\)
instead of 1, while its homogeneous step amplification is exactly
zero. The local tracking error for this fixed smooth ODE is
\(-h^4/4\); for scaled stiff samples \(h\lambda(hc_i)=-1-c_i\)
it is \(-h^2/4\). Neither calculation contradicts the fixed-system
convergence orders in the literature on [weak stage order](https://doi.org/10.1137/22M1483943).

The [exact replay](rhs-bias-check.py) checks the general path formula
against direct stage substitution, including repeated-clock cases.

For \(\lambda(t)=-1-t^2\), \(m=2\), and a unit step, classical RK4
(repeated midpoint clock) has tracking error \(5/48\) and homogeneous
gain \(7/24\). In contrast, trapezoidal RK tracks \(t^2\) exactly
for every negative damping: its last stage satisfies
\((1-\lambda(1)/2)(Y-1)=0\) and equals the output. The two-stage SDIRK
with common diagonal \(1/3\), \(a_{21}=1/3\) and
\(\mathbf b^\top=(1/2,1/2)\) satisfies \(c_2=2a_{22}\) and has order
two, but on the same variable-damping example its tracking error
is \(-77/555\) and its homogeneous gain \(707/2960\).

## Global stiff-family order reduction of a published high-WSO method

Consider the fourth-order, six-stage method of weak stage order three
in [Biswas et al., Appendix A.1](https://arxiv.org/pdf/2310.02817#page=21).
For \(h=1/N\), apply it on \([0,1]\) to
\[
 y'=t+\frac{z(t)}h(y-t^2/2),\qquad y(0)=0.
\tag{1}
\]
The exact solution is always \(t^2/2\). The following three choices
of scaled damping exhibit different endpoint behavior:
\[
\begin{array}{c|c}
z(t)&y_N-1/2\\ \hline
-1&0\ \text{exactly}\\
-(1+t)/2& (61/2160)h^3+o(h^3)\\
-1+(1-t)^2/2& (62167/1069200)h^4+o(h^4)
\end{array}
\tag{2}
\]
All three have a uniformly contractive homogeneous numerical step
for sufficiently small \(h\). The affine and quadratic profiles
take values in the same interval \([-1,-1/2]\), but in the second
one the slope at the final time vanishes. These are convergence
statements about *families* whose stiffness increases as \(1/h\),
not about a fixed ODE, and do not contradict the constant-operator
weak stage order theory. No additional intrinsic score is proposed.

### Proof

Let \(D\) be diagonal with entries \(z(t_n+hc_i)\), and let
\[
 \mathbf q\coloneqq A\mathbf c-\mathbf c^{\odot2}/2.
\tag{3}
\]
Subtract the exact quadratic at each of the stages. If
\(e_n=y_n-t_n^2/2\), the vector of stage errors is
\((I-AD)^{-1}(e_n\mathbf1+h^2\mathbf q)\).
The forcing quadrature is exact, so
\[
 e_{n+1}=G(D)e_n+h^2 F(D),\qquad
 F(D)\coloneqq \mathbf b^T\!D(I-AD)^{-1}\mathbf q,\quad
 G(D)\coloneqq 1+\mathbf b^T\!D(I-AD)^{-1}\mathbf1.
\tag{4}
\]
The inverse is a finite polynomial because the method is explicit.
The rational tableau satisfies all eight classical order conditions
through four; furthermore \(\mathbf b^T\!A^j\mathbf q=0\) for
\(0\le j\le5\), thus \(F(zI)=0\) identically.
Its stability polynomial is the degree-four exponential truncation
\(R(z)=G(zI)\), with \(3/8\le R(z)\le233/384\) on
\([-1,-1/2]\). Uniform continuity gives the asserted contraction for
smooth profiles as \(D-z(t_n)I=O(h)\).

Differentiating \(F\) with respect to the sampled diagonal gives
\[
 L_k(z)\coloneqq
 \mathbf b^T\!(I-zA)^{-1}C^k(I-zA)^{-1}\mathbf q .
\tag{5}
\]
In particular, \(L_0=0\), and the exact coefficients of the next
two polynomials are
\[
\begin{aligned}
 L_1(z)&= z/40-31z^2/4320+z^3/320,\\
 L_2(z)&=15677z/498960-18397z^2/2993760+67z^3/24640 .
\end{aligned}
\]
They can be computed by expanding the two finite inverses:
the coefficient of \(z^\ell\) is
\(\sum_{i+j=\ell}\mathbf b^T\! A^i C^k A^j\mathbf q\).
The inserted clock matrix is precisely what is absent from the
constant-operator cancellation.

For a smooth \(z\) taking values in the interval above,
\(D=z(t_n)I+h z'(t_n)C+O(h^2)\).
Consequently
\[
 h^{-3}e_N\longrightarrow
 \frac{z'(1)L_1(z(1))}{1-R(z(1))}.
\tag{6}
\]
Indeed, unroll (4) as a sum of forcing terms times subsequent
gains. For each fixed number of steps back from the end, the
scaled forcing tends to \(z'(1)L_1(z(1))\) and all subsequent
gains tend to \(R(z(1))\). The uniform geometric contraction
and bounded scaled forcing justify passing the limit through
the sum. This immediately yields the affine coefficient in (2);
constant damping gives zero in every step without a limiting
argument.

For the profile flat at the endpoint, write \(t_n=1-kh\),
where \(k=1,2,\ldots,N\). Then
\[
 D=-I+\tfrac12 h^2(kI-C)^2 .
\]
For fixed \(k\), differentiating the finite polynomial at \(-I\)
and using \(L_0=0\) shows
\[
 h^{-2}F(D)\longrightarrow
 -k L_1(-1)+\tfrac12 L_2(-1).
\]
The scaled forcing is bounded by a constant times \(k+1\)
uniformly in \(N\): expand around \(z(t_n)I\), where \(F=0\),
and use \(\|D-z(t_n)I\|=O(h^2(k+1))\).
Thus the same geometric argument, now dominated by a summable
polynomial times a geometric sequence, gives
\[
 \lim_{h\to0}h^{-4} e_N
 =-\frac{L_1(-1)}{(1-R(-1))^2}
   +\frac{L_2(-1)}{2(1-R(-1))}
 =\frac{62167}{1069200}.
\tag{7}
\]

The [independent exact replay](wso-variable-damping.py) transcribes
the published rational tableau, verifies its eight ordinary order
conditions and all constant-operator defect cancellations through
weak stage order three, then checks direct RK stages against (4)
at \(N=2,4,8,16\) for each of the three profiles. At \(N=8192\),
the floating-point recurrence gives scaled endpoint errors
0.0282398161 and 0.0581434713, respectively, versus the limits
0.0282407407 and 0.0581434718. The homogeneous gains are below one
in every replay. This is a written asymptotic proof and an exact
rational regression, not a Lean certificate. Note that the flat
profile has third-order error at the midpoint: applying (6) with
final time \(1/2\) gives \(e_{N/2}/h^3\to18619/732330\) for even
\(N\). The same replay verifies this limit. An endpoint-only
score may therefore conceal the order reduction.

### The full published panel and a cancellation control at fixed stability polynomial

The first variation in (5) is nonzero for every one of the seven
high-WSO methods in the paper, on every positive-degree monomial defect covered by
their weak stage order. For quadratic tracking specifically, the
affine scaled damping of (2) gives the following signed endpoint
coefficients of \(h^3\). The exact polynomial and limiting coefficient
are computed from the rational tableaux, not fitted from a convergence
plot.

| Stages, classical order, WSO | Coefficient of \(h^3\) |
|:---|---:|
| (3,2,2) | −0.125000 |
| (4,3,2) | 0.012500 |
| (5,3,3) | −0.084943 |
| (6,4,3) | 0.028241 |
| (7,4,4) | 0.028840 |
| (8,5,4) | −0.005229 |
| (9,5,5) | −0.005482 |

Both published fifth-order methods consequently lose two orders on
this family, even though their homogeneous stability polynomials are
identical, \(R(z)=\sum_{k=0}^5z^k/k!\). However, this particular
mechanism can be cancelled without changing that polynomial.

In fact, parallel composition of the last two methods, sharing their
common initial stage, permits a 16-stage method with output equal
to \(\frac{65}{3}\) times the eight-stage output minus
\(\frac{62}{3}\) times the nine-stage output. These coefficients sum
to one. The ordinary order conditions, constant-operator weak-stage
conditions and stability polynomial are linear in the output row
on the concatenated tableau. Hence the composite has classical
order exactly five, weak stage order at least four, and the same
stability polynomial. Exact replay verifies all rooted-tree order
conditions through five. Its first-variation polynomial is identically
zero because the two parent polynomials are
\[
 L_{1,8}(z)=\frac{31}{4680}z^2,\qquad
 L_{1,9}(z)=\frac{1}{144}z^2,
 \qquad
 \frac{65}{3}L_{1,8}-\frac{62}{3}L_{1,9}=0.
\]
This is an explicit counterexample to a universal claim that high-WSO
methods must lose order on affine scaled damping for quadratic
tracking. It is not an all-ODE order guarantee.

To compute the next coefficient, expand (4) for \(D=zI+wC\).
Writing \(U=(I-zA)^{-1}\), the coefficient of \(w^2\) in
\(F(D)\) is
\[
 M(z)\coloneqq \mathbf b^T\!U C U A C U\mathbf q .
\]
Because both the constant term and the first variation vanish, the
same contraction argument as in (6), with \(w=-h/2\), gives
\[
 \lim_{h\to0}\frac{y_N-1/2}{h^4}
 =\frac{M(-1)}{4(1-R(-1))}
 =\frac{5}{15504}.
\]
The exact polynomial replay evaluates the cancellation symbolically
before converting to floating point; at \(N=8192\) the scaled
error is 0.000322498776 versus the predicted 0.000322497420.

The price of this cancellation is large output coefficients. The
output-weight 1-norms are approximately 58, 204, and 5481 for the
eight-stage parent, nine-stage parent and composite. In ordinary
direct computation this matters. The following absolute endpoint
errors are for the same scalar equation, with the same step size.
The reference is the exact-coefficient transfer recurrence; the
other columns use binary32 or binary64 operations, including format
conversion of the tableau, serial sums of increments, and a single
addition to the state per step.

| Method | Steps | Reference | Binary32 | Binary64 |
|---|---:|---:|---:|---:|
| 8-stage | 16 | 1.29e−6 | 1.19e−6 | 1.29e−6 |
| 9-stage | 16 | 1.36e−6 | 1.79e−7 | 1.36e−6 |
| 16-stage composite | 16 | 4.93e−9 | 5.88e−5 | 4.93e−9 |
| 8-stage | 256 | 3.12e−10 | 3.28e−7 | 3.12e−10 |
| 9-stage | 256 | 3.27e−10 | 5.25e−6 | 3.27e−10 |
| 16-stage composite | 256 | 7.51e−14 | 9.02e−5 | 8.39e−14 |
| 16-stage composite | 1024 | 2.93e−16 | 1.56e−4 | 1.27e−13 |

An exact rational replay of the independently rounded coefficients
separates coefficient conversion from subsequent arithmetic. For the
composite at 16 steps in binary32, the conversion error is about
\(1.55\times10^{-5}\); the remaining arithmetic error has magnitude
about \(7.43\times10^{-5}\). Both greatly exceed the ideal truncation
error of \(4.93\times10^{-9}\).

This is an intentionally ill-conditioned control, not a recommended
new scheme. It separates three distinct questions: absolute
stability (identical), exact weak-stage-order response to varying
damping (improved), and finite-precision behavior (often much worse).
The selected algebraic response should remain a contextual diagnostic,
not a mandatory new score for general RK tableaux.

Reproduce with [wso-jet-panel.py](wso-jet-panel.py) and the
[normalized exact coefficient data](wso-panel.json). The seven source
tables are from the authors' [ERK_Coefficients.md](https://github.com/abhibsws/High_WSO_ERK_Methods/blob/main/ERK_Coefficients.md),
SHA-256 of the downloaded source
`03dc6d9b5f65ec5a49221c9e4d524952462052f9641aad9ec086c3a99315b00d`.
Only numerical tableau entries were normalized into JSON. The replay
verifies every advertised ordinary order and weak-stage-order
condition, every constant and first-order coefficient of the affine
transfer, the composite's cancellation and second coefficient, and
direct rational stages against the transfer for 4 and 8 steps.
All eight methods have the stated limits and remain contractive in
the convergence test. This is a written argument and exact replay,
not a Lean certificate.
