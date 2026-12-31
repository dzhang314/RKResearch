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

### A bounded-coefficient construction for exact polynomial-damping tracking

The extreme signed mixture above is unnecessary if more stages are
acceptable. Extending the truncated-polynomial parallel Picard
construction of [Biswas et al., Theorem 3.1](https://arxiv.org/pdf/2310.02817#page=9)
gives the following general result.

**Theorem.** Let \(p\ge2\) and \(r\ge0\). There is an explicit
Runge–Kutta method of classical order exactly \(p\), with
\[
 s=1+(p-1)(p+r)
\tag{8}
\]
stages, that exactly tracks every polynomial trajectory \(g(t)\)
of degree at most \(p\) on
\[
 y'=g'(t)+\lambda(t)(y-g(t)),\qquad y(t_0)=g(t_0),
\tag{9}
\]
for every polynomial damping \(\lambda\) of degree at most \(r\).
There is no bound on the amplitude of \(\lambda\) and no step-size
restriction for this exact-arithmetic assertion. The stability
polynomial is the exponential truncation through degree \(p\).
The construction uses rational coefficients; more generally it
works over a commutative unital ring with \(p!\) invertible and
\(p+r+1\) nodes (including zero) having pairwise unit differences.

**Construction.** Choose \(p+r+1\) distinct clocks including zero
and identify vectors on those clocks with polynomials of degree
at most \(p+r\), by interpolation. Define the truncated primitive
\[
 \mathcal I_p\left(\sum_{k=0}^{p+r}a_k X^k\right)
 \coloneqq\sum_{k=0}^{p-1}\frac{a_kX^{k+1}}{k+1}.
\tag{10}
\]
Let \(B\) be its matrix on clock-value vectors and
\(\mathbf w^T\) the row obtained by evaluating this primitive at
one. Starting with the common explicit stage at zero, use
\(p-1\) Picard layers. The first layer is the forward Euler
predictor at every clock. Each subsequent layer uses \(B\) applied
to the previous layer's slopes. The output uses \(\mathbf w^T\)
on the last layer. Every zero-clock stage is the original initial
stage, because the primitive vanishes at zero. Merging them gives
(8). This recovers the constant-damping high-WSO construction when
\(r=0\), with the additional zero-clock consolidation.

Induction on rooted trees verifies order. The first layer gives
the correct monomial Butcher weight vectors through order two.
Each application of \(B\) integrates the lower-degree child
monomials exactly, so one more layer increases the guaranteed
order of those vectors by one. On the final layer,
\[
 \boldsymbol\Phi_t(A)=\frac{|t|}{t!}\mathbf c^{\odot(|t|-1)}
 \qquad (|t|\le p),
\]
where the vector on the right is restricted to that layer.
The output row integrates each such monomial exactly on
\([0,1]\), proving the classical order conditions. The explicit
stage dependency graph has longest path length at most \(p-1\).
Thus the stability polynomial has degree at most \(p\), and the
order conditions identify it as the degree-\(p\) exponential
truncation, establishing exact classical order.

**Exact tracking.** Normalize a step to the clock variable \(X\).
The sampled scaled damping \(h\lambda(t_n+hX)\) is a polynomial
of degree at most \(r\). With exact data at the start, the
first-layer stage error is the difference between the Euler
predictor and \(g(t_n+hX)\); as a polynomial it is divisible by
\(X^2\) and has degree at most \(p\).
On each later layer the stage error is precisely
\(\mathcal I_p\) applied to the product of the scaled damping
and the previous layer's error: the exact derivative of the
trajectory is integrated exactly. If the previous error is
divisible by \(X^k\) and has degree at most \(p\), the product
has degree at most \(p+r\), so interpolation introduces no aliasing,
and the primitive produces an error divisible by \(X^{k+1}\)
of degree at most \(p\). After the \(p-2\) remaining layers,
the error is a multiple of \(X^p\). Multiplying once more by
the damping and applying the output row gives zero, because
\(\mathcal I_p\) discards every monomial of degree at least
\(p\). The exact derivative contribution to the output is the
correct trajectory increment. Hence the new endpoint is exactly
\(g(t_n+h)\), completing the induction over steps.

The construction also explains a uniform-stiffness convergence
guarantee for nonpolynomial data. For smooth real \(g,z\), put
\(\lambda(t)=z(t)/h\) and assume that the scaled damping remains
in a compact interval where \(|R(z)|<1\). On each step Taylor
expansion of \(g\) through degree \(p\) and \(z\) through
degree \(r\) gives the exactly tracked polynomial terms.
The trajectory remainder contributes \(O(h^{p+1})\);
the damping remainder contributes \(O(h^{r+1})\) multiplied by
the \(O(h^2)\) stage errors of the polynomial trajectory.
All stage maps are finite polynomials in the bounded damping
samples, so these estimates are uniform. The homogeneous
amplification converges uniformly to \(R(z)\) and is contractive
for sufficiently small steps. Summing its geometric error
recurrence gives global error
\(O(h^{\min(p+1,r+3)})\). If \(z\) is itself polynomial of
degree at most \(r\), the second remainder is identically
zero and the guarantee becomes \(O(h^{p+1})\).
This is a uniform-stiffness family result, not a general fixed
ODE or nonlinear stiff order statement.

**Exact and numerical tests.** For \(p=5,r=1\), use the seven
nodes \(-3/2,-1,-1/2,0,1/2,1,3/2\). The resulting 25-stage
method has output-weight 1-norm \(341/270\approx1.263\),
maximum row 1-norm 14.959375 and maximum stage coefficient
4.825. All its fifth-order conditions pass exact replay; it
has the same stability polynomial as the two published
fifth-order methods and the 16-stage mixture. It tracks the
affine damping quadratic exactly, not merely to fourth order.
At 16, 64, 256 and 1024 dyadic steps, the computed binary32
and binary64 endpoints were exactly 1/2. For a non-dyadic
255-step calculation, binary32 endpoint error was
\(5.96\times10^{-8}\), versus \(9.54\times10^{-7}\) and
\(2.32\times10^{-6}\) for the two published parents.
The clocks extend outside \([0,1]\); therefore the RHS must be
defined on the enlarged clock interval. Restricting the same
construction to the equally spaced unit grid incurs output
1-norm \(22207/15\), so node placement matters.

For a nonpolynomial target \(g(t)=e^t\), with
\(z(t)=-(1+t)/2\), 60-digit direct-stage computations give:

| Steps | 8-stage published | 9-stage published | 25-stage Picard |
|---:|---:|---:|---:|
| 16 | 2.95e−6 | 3.13e−6 | 3.37e−10 |
| 64 | 5.21e−8 | 5.47e−8 | 8.56e−14 |
| 256 | 8.39e−10 | 8.80e−10 | 2.11e−17 |
| Observed final order | 2.986 | 2.986 | 5.995 |

With quadratic scaled damping \(z(t)=-(1+t^2)/2\), the
\(r=1\) method's exact quadratic-tracking errors display
fourth-order convergence, while the \(r=2\) method already
tracks exactly, as predicted.

The [self-contained replay](polynomial-damping-picard.py)
checks 612 rooted-tree order conditions and 168 exact
variable-damping/trajectory pairs for \(2\le p\le7\),
\(0\le r\le3\), along with the finite-precision and
multiprecision comparisons above. This is a written construction and exact rational verification, with
the exact-tracking and nodal reconstruction argument independently
formalized below; no claim of optimal stage count is made.
It offers a controllable accuracy mechanism with moderate
coefficient magnitudes, unlike the signed mixture, at the
price of extra stages. The polynomial-damping extension of
the published Picard construction is not asserted as a
literature novelty.


**Lean certificate for the tracking mechanism.** The shared
[PolynomialTracking module](../../lean/RKCert/ReviewedNative/PolynomialTracking.lean)
formalizes the truncated primitive, its linearity and coefficient
formula, the increase in vanishing order under polynomial damping,
and exact termination of the Picard iteration. It uses Mathlib's
Lagrange interpolation to prove that the sampled layers reproduce the
polynomial iterates when the number of distinct nodes exceeds
\(p+r\). The theorem `sampled_endpoint_exact` gives the exact endpoint
for arbitrary trajectory and damping polynomials with the stated
degree bounds over every characteristic-zero field. The theorem
`sampledPrimitive_eval` identifies the actual block and output
coefficients as evaluations of the integrated cardinal polynomials;
`primitiveRow_zero` and `primitiveRow_sum` prove zero origin rows
and the clock row sums. The companion [PolynomialTrackingOrder module](../../lean/RKCert/ReviewedNative/PolynomialTrackingOrder.lean) verifies ordinary rooted-tree order and the shared-origin stage count. It proves the monomial identities for the cardinal rows, uses the existing height-unroll theorem, and contracts all literal zero rows using the existing causal-stage quotient. The resulting tableau, indexed chronologically by a finite ordinal, has exactly order p with 1+(p−1)m stages for m+1 distinct nodes including zero and p≤m+1. Taking m=p+r gives the stated count. The [PolynomialTrackingStep module](../../lean/RKCert/ReviewedNative/PolynomialTrackingStep.lean) links the nodal recurrence to the literal scalar stage equations, including the actual tableau clocks and the pushforward to the shared-origin tableau. It proves uniqueness of the stage solution by strict triangularity. The theorem `exists_exact_tracking_tableau` combines the exact ordinary order, stage count, and exact tracking of the same tableau; `exists_exact_tracking` chooses consecutive integer clocks, establishing the full existence theorem over every characteristic-zero field.
The [audit](../../lean/AuditPolynomialTracking.lean) checks the
19 principal statements on Lean 4.34.1, 4.36.0 and 4.37.1.

The [order audit](../../lean/AuditPolynomialTrackingOrder.lean) checks 12 additional statements, including the exact failure of the next tall condition, on the same three Lean versions.

The [step audit](../../lean/AuditPolynomialTrackingStep.lean) checks 12 further statements, including the single unified existence theorem, on Lean 4.34.1, 4.36.0 and 4.37.1. The asymptotic smooth-family estimate and finite-precision empirical results remain outside this algebraic Lean certificate.

## Terminal quadrature compression: a 23-stage fifth-order method

The full interpolation block is not required at the final output: it
is sufficient to reproduce one scalar functional. Write
\(\mu_j=1/(j+1)\) for \(j<p\), and \(\mu_j=0\) for \(p\le j\le p+r\).
A rule on distinct final clocks \(x_i\) with weights \(w_i\) satisfying
\[
\sum_i w_i x_i^j=\mu_j,\qquad 0\le j\le p+r,
\]
can replace the last full grid in the Picard method. To see this,
keep the first \(p-2\) layers unchanged. In the final layer evaluate
the same integrated interpolation polynomial at the new clocks.
The state values there are exactly the corresponding Picard
polynomial values, since the preceding layer reconstructs the
right-hand side polynomial. The final right-hand side again has
degree at most \(p+r\); thus the new output rule gives exactly its
truncated integral at 1. The same induction on rooted trees gives
the exact normalized clock monomials through order \(p\), and the
new output rule integrates each one correctly. The depth stays
\(p-1\), so the stability polynomial is still \(P_p\).
If the final rule has \(k\) nonzero clocks, the number of stages is
\[
s=1+(p-2)(p+r)+k.
\]
The zero clock is shared with the initial stage. This proof gives
a general method for compressing the last layer, not a minimum
stage theorem for all tracking tableaux.

**Exact example, p=5 and r=1.** Let
\[
 Q(X)=X(X+4/3)(X+2/3)
      \left(X^2-\frac{27552}{10621}X+
                       \frac{15312}{10621}\right).
\]
The two quadratic roots are approximately 0.80646729 and
1.78763873. The discriminant is \(108597696/112805641>0\);
the five nodes are distinct. For the functional defined by
the moments above, direct rational arithmetic gives
\(\mu(Q)=\mu(XQ)=0\). The integral of the degree-four
Lagrange interpolant therefore gives exact moments through
degree six: polynomial division by Q leaves a remainder of
degree at most four, and the quotient has degree at most one.
The weights are approximately
\((0.522164,0.017315,-0.107999,0.576067,-0.007547)\)
at the ordered list \((0,-4/3,-2/3,0.806467,1.787639)\).
Use those same five clocks, together with \(-13/8,3/2\), in
each of the first three layers. Only the five contributing
clocks are needed in the last layer. This is a real quadratic
field tableau of exactly order five.

| Measure | Original 25 stages | Compressed 23 stages |
|---|---:|---:|
| Output weight 1-norm | 1.2630 | 1.2311 |
| Largest stage-row 1-norm | 14.9594 | 9.0961 |
| Largest absolute stage coefficient | 4.8250 | 2.9240 |
| Largest absolute clock | 1.5000 | 1.7876 |
| 60-digit exp-target error, 256 steps | 2.1109e−17 | 2.1115e−17 |

The extra exterior-clock reach is a tradeoff, not a guarantee of
improved floating-point error on every problem. On the affine damping
quadratic control the two methods have the same binary32 endpoint
error at 63 and 255 steps (one binary32 ulp at 1/2), and both are
exact at 1024 dyadic steps. The smooth affine-damping exponential
control retains almost exactly sixth-order endpoint convergence.

**Optimality within the full-block reconstruction architecture.**
The moment matrix \((\mu_{i+j})_{0\le i,j\le3}\) has determinant
\(-619/288000\). Every quadrature on at most three sites has
rank at most three, so it cannot reproduce these moments. If a
four-site rule includes zero, its monic nodal polynomial must
be
\[
X^4+\frac4{11}X^3+\frac{48}{11}X^2-\frac{192}{55}X.
\]
Indeed, orthogonality against 1, X, X² and the zero constant
term determine these four coefficients uniquely. The cubic
factor is strictly increasing on the real line (its derivative
has negative discriminant and positive leading coefficient);
it cannot have three distinct real roots. Thus at least four
nonzero final clocks are needed.

Moreover, if a full-block primitive is required to reproduce
**every** polynomial of degree at most \(p+r\) at at least \(p-1\)
distinct nonzero receiving clocks, it needs at least \(p+r\)
nonzero donor clocks. Otherwise adjoin the free zero clock and
let Q be the product of the distinct nodal factors. Its degree
is at most \(p+r\), and Q vanishes at every donor. Any linear
reconstruction must therefore give zero at every receiving
clock for Q. Its truncated primitive is a polynomial of degree
at most p, with a double zero at 0 (since Q(0)=0) and at least
p−1 other distinct zeros. It must vanish identically. Its
coefficient formula then forces X^p to divide Q, impossible
for p≥2 because Q has a simple zero at 0. Applying this argument
backwards from the four final nonzero clocks proves the 23-stage
lower bound *within this architecture*, which also requires the
terminal moment reproduction above. This is not a lower bound
for arbitrary polynomial-tracking ERK methods.

The [exact replay](picard-output-compression.py) uses the quadratic
coefficient field, checks all 17 rooted-tree conditions, the
next tall failure and 15 independent trajectory/damping pairs,
and compares direct 60-digit and binary32/64 calculations.
The [generic compression certificate](../../lean/RKCert/ReviewedNative/PolynomialTrackingOutput.lean) and the [literal 23-stage real instance](../../lean/RKCert/ReviewedNative/PolynomialTracking23.lean) are verified on Lean 4.34.1, 4.36.0 and 4.37.1. They prove exact order five, failure of order six and the full scalar stage equations with exact polynomial tracking. The scoped optimality proof remains a written exact-arithmetic argument.

## Uniform real terminal quadrature compression

For every integer \(p\ge3\) and \(r\ge0\), the truncated
integration functional through degree \(M=p+r\) has a rule with
the origin and at most \(r+\lceil p/2\rceil\) other distinct real
nodes, with algebraic real coefficients. Thus the full-block Picard
construction has a real order-p tableau with the exact polynomial
tracking property and
\[
s\le 1+(p-2)(p+r)+r+\lceil p/2\rceil
   =1+(p-1)(p+r)-\lfloor p/2\rfloor.
\]
The same statement holds over any real closed field. For p=2
the original uncompressed construction is retained. This is an
upper bound specifically for the tracking property, not an
improvement of ordinary ERK minimum stage counts.

**Proof.** Put \(d=\lfloor p/2\rfloor\), \(e=M-2d\), and for
positive T set
\[
W_T(X)=X\prod_{j=1}^{e}\left(1+\frac{X}{jT}\right).
\]
Find a monic polynomial \(P_T\) of degree d with
\(\mu(X^j W_T P_T)=0\) for \(0\le j<d\).
Here μ denotes the truncated integral functional, with moments
1/(i+1) for i<p and zero above. These are d linear equations
for the d lower coefficients. As T tends to infinity, their
matrix tends to the positive definite Gram matrix for
\(1,X,\ldots,X^{d-1}\) and the measure \(x\,dx\) on [0,1] (its
largest moment index for μ is 2d−1<p). Hence the system has an
invertible matrix for sufficiently large T, and its solution
converges coefficientwise to a monic polynomial P.
The limiting Gram positivity, nonsingularity, and monic-polynomial
existence are formalized algebraically (using the existing unit-beta
square mass and Hankel residual solver) in
[PolynomialTrackingTerminalGram](../../lean/RKCert/ReviewedNative/PolynomialTrackingTerminalGram.lean).

The limiting polynomial P is orthogonal to all polynomials of
degree below d for the truncated functional
\(J(F)=\mu(XF)\). On squares of nonzero polynomials of degree below d,
this functional is strictly positive, because their products with X
have degree at most 2d−1<p. This positivity alone forces P to have
d distinct real roots. Indeed, if a repeated real root or a nonreal
conjugate pair occurred, we could factor
\[
P=((X-a)^2+b)S,\qquad b\ge0,\qquad \deg S=d-2.
\]
Orthogonality against S would yield
\[
0=J(PS)=J(((X-a)S)^2)+bJ(S^2)>0.
\]
This contradicts positivity on squares. In particular, the highest
moment of J need not be positive or even resemble ordinary
integration. Interlacing is unnecessary here. The factor obstruction
and real-root theorem are formalized in
[PositiveMomentQuadratic](../../lean/RKCert/ReviewedNative/PositiveMomentQuadratic.lean)
and [PositiveMomentRealRoots](../../lean/RKCert/ReviewedNative/PositiveMomentRealRoots.lean).

If p is odd, all the limiting orthogonality equations are the usual
ones for \(x\,dx\). A root at zero would give P=XS, and then
\(J(PS)=\int_0^1 x^2S(x)^2\,dx>0\), impossible.
For even p=2d, only the final equation differs from ordinary
orthogonality. The root zero cannot occur in this case either.
If \(P(X)=XR(X)\), then R is the monic
degree-(d−1) orthogonal polynomial for \(x^2\,dx\).
The last truncated equation would give
\[
\int_0^1 x^{d+1}R(x)\,dx=\frac1{2d+1}.
\]
The left side equals \(\int_0^1 x^2 R(x)^2\,dx\) by orthogonality.
This is strictly less than the squared norm of the monic
polynomial \(x^{d-1}\), namely 1/(2d+1), since d≥2 and
\(x^{d-1}\) is not orthogonal to 1. Contradiction. Both the odd and even nonzero-root arguments are
formalized in PolynomialTrackingTerminalGram, without analytic integration.

In either case, isolate the d simple nonzero roots in disjoint
bounded intervals not containing zero. The signs at their
endpoints persist for sufficiently large T, yielding d distinct
nonzero real roots of \(P_T\); the exterior roots −jT are outside
these intervals. Hence \(Q=W_T P_T\) has exactly
\(1+e+d=1+r+\lceil p/2\rceil\) distinct real roots. Polynomial
division by Q of any polynomial through degree M leaves a
remainder of degree <deg Q and quotient of degree at most d−1.
The chosen orthogonality kills that quotient times Q.
Lagrange integration on the roots therefore reproduces all
required moments. Choose rational T sufficiently large to
make all coefficients and nodes algebraic. The existence of
distinct roots and all moment equations is a first-order
statement over the rational field, so it transfers to any
real closed field. Complete the terminal grid to M+1 distinct
donor nodes in the earlier layers. Its zero node is shared.
The proof is written; the generic compression/actual-stage
transport theorem in PolynomialTrackingOutput and its vector
extension are Lean-certified. The last division-and-interpolation
step is also covered by the shared
[finite nodal exactness theorem](../../lean/RKCert/ReviewedNative/FiniteGaussianNodalLift.lean):
for any field and cutoff D at least the nodal degree n, cardinal
quadrature is exact through D if and only if the nodal polynomial
annihilates monomials of degrees 0 through D−n. The existing
Gaussian cutoff 2n−1 is now a corollary of the same theorem.
The existence of the required real split nodal polynomial and
all-order terminal quadrature is now formalized in
[PolynomialTrackingTerminalRealNodes](../../lean/RKCert/ReviewedNative/PolynomialTrackingTerminalRealNodes.lean).
The formal proof uses finite sign brackets around the simple nonzero
limiting roots, transported by continuity of the residual coefficients.
The uniform actual-stage embedding is supplied by
[PolynomialTrackingTerminalGrid](../../lean/RKCert/ReviewedNative/PolynomialTrackingTerminalGrid.lean)
and [PolynomialTrackingCompressedGrid](../../lean/RKCert/ReviewedNative/PolynomialTrackingCompressedGrid.lean).
The first enumerates the distinct active terminal nodes first on the full donor grid,
with the origin distinguished and all extra donor weights zero. The second
retains the complete earlier layers and exactly M−floor(p/2) final nonzero-clock
slots, preserving the actual coupled stage equations and ordinary order exactly p.
The theorem `exists_compressed_real_tracking_all` gives a single tableau
for the scalar and every coordinate-indexed vector tracking problem. All seven
new audit entries and the eleven entries of the concrete 23-stage certificate
pass Lean 4.34.1, 4.36.0 and 4.37.1. The latter now uses the shared
embedding and moment theorem, eliminating 104 lines of specialized proof.
The algebraic-number and real-closed-field transfer arguments above are not yet formalized.

**A stronger B-series identity.** Set M=p+r (or the general
interpolation budget). These tableaux reproduce every rooted-tree
condition through order p, and every elementary weight of order
p+1 through M+1 is identically zero. This holds for every donor grid
and every terminal replacement reproducing the required moments.
Indeed, induction on the rooted tree shows that the factorial-normalized
weight vector of the primitive block is either zero or the monomial
of degree |t|−1 in the clocks, as long as |t|≤M+1.
Integrating a child of order at most p produces its exact next monomial;
integrating a larger child produces zero. Rooted sums multiply the
normalized columns. The terminal weights annihilate the monomial of
degree |t|−1≥p, and height unrolling, origin merging and principal
restriction do not change this conclusion.

Thus the method's B-series through order M+1 is exactly the order-p
Taylor polynomial of the true solution: unlike matching just the
linear stability polynomial, this matches *all* nonlinear coefficients
to that truncated series. Every signed relative residual of the next
grade is −1, so the principal relative maximum is exactly 1 and its
Euclidean norm is the square root of the number of order-(p+1) trees.
These principal norms are independent of the node selection even when the
tableaux have very different numerical conditioning. Finite-step
truncation differences cannot appear before order M+2; arithmetic and
coefficient-rounding effects may differ at much lower grades.
The same exact identity holds for the compressed real tableau, and
its algebraic transport is valid over characteristic-zero fields.

An independent [integer replay](picard-series-check.py) evaluates the
actual full explicit matrices of 15 rational configurations (p=2,…,6,
r=0,1,2) on every tree through M+1: 1,323 exact identities pass. The
following grade has 627 nonzero elementary weights in total, so
zero-extension beyond the proven cutoff is not automatic. These are
constructed controls, not new independent application samples.
The formalization is in
[PolynomialTrackingSeries](../../lean/RKCert/ReviewedNative/PolynomialTrackingSeries.lean)
and `exists_compressed_real_tracking_full_series`.

**Why full donor layers cannot be compressed independently.**
Over any characteristic-zero field, suppose values of every polynomial of
degree at most M on a set S determine its truncated primitive at a set T
of more than p distinct targets, with p≥2. Then S must have at least M+1
nodes. Otherwise the nodal polynomial Q of S has degree at most M, and
its zero samples imply that its primitive vanishes on T. That primitive
has degree at most p and so is identically zero. Its first two
coefficients imply that Q has zero constant and linear coefficients,
contradicting the simplicity of its roots. This proves a sharp limitation
on exact polynomial transfer, not on arbitrary RK tableaux: an
improvement of the earlier layers must use restricted stage data or change
the architecture, not just omit donor clocks while demanding the same full
transfer. The [shared lower bound](../../lean/RKCert/ReviewedNative/PolynomialTrackingDonorLower.lean)
and its linear-map corollary pass all three Lean pins.

**Lower bounds on the number of nonzero terminal nodes.** Let n
be the number of distinct nonzero nodes with associated weights.
For p≥2, the first moment is nonzero. The r+1 consecutive moments
p through p+r vanish. If n≤r+1, the first n of these equations
form a transposed Vandermonde system in the weights multiplied by
the pth powers of the clocks. Distinct nonzero clocks give an
invertible matrix and all those weights vanish, a contradiction.
Consequently n≥r+2 over every characteristic-zero field; this
argument is [Lean-certified](../../lean/RKCert/ReviewedNative/PolynomialTrackingTerminalLower.lean).
A further lower bound is the rank of any shifted moment matrix
\((\mu_{i+j+1})_{0\le i,j<h}\) for 2h−1≤M, which factors
through the nonzero nodes. For r=0 and p even this matrix with
h=⌈p/2⌉ is positive definite. For r=0 and p odd its top-left
(h−1)-square block is positive definite and its last diagonal
entry is zero with nonzero off-diagonal column, so it is
invertible by the Schur complement. The same last argument
applies to r=1 with p even. In these cases the terminal-node
upper bound is optimal at every p≥3; this does not assert
optimal total stage count.

**A stronger bound over ordered fields.** For p≥5 the number n
of nonzero terminal nodes is at least r+3, so the construction
is optimal for all r at p=3,4,5,6.

Indeed, suppose n=r+2, the boundary case of the Vandermonde bound.
The nodal polynomial including the origin is proportional to
\(XR(X)\), where normalize
\[
R(X)=\prod_{i=1}^{n}(1-y_iX)
    =1-aX-bX^2-cX^3+\cdots,
\qquad y_i=1/x_i.
\]
The moments imply \(\mu(X^{j+1}R)=0\) for every j from 0 to
p−3, since the degree is at most M. The last three such equations
are triangular and give
\[
a=\frac{p}{p-1},\qquad
b=\frac{p}{(p-2)(p-1)^2},\qquad
c=\frac{p(p^2-p+2)}{(p-3)(p-2)(p-1)^3}.
\]
All three are positive and \(ac>b^2\), by direct comparison.
(The identity remains valid when n<3 by taking missing
coefficients to be zero, which is already a contradiction.)
Newton's identities give
\[
S_2\coloneqq\sum_i y_i^2=a^2+2b,\qquad
S_3\coloneqq\sum_i y_i^3=a^3+3ab+3c.
\]
But
\[
S_3>S_2(a+b/a),\qquad (a+b/a)^2\ge S_2.
\]
The first inequality follows from \(ac>b^2\): the right hand
side of the first inequality is \(a^3+3ab+2b^2/a\).
Consequently \(S_3^2>S_2^3\). For actual real reciprocals,
Cauchy–Schwarz and the nonnegative cross terms in \(S_2^2\)
give
\[
S_3^2\le S_2\sum_i y_i^4\le S_2^3,
\]
a contradiction. The argument uses ordered-field structure,
not real completeness, nor positivity of the quadrature weights.
Together with the ordinary Vandermonde bound, it matches the
upper bound for p=3 to 6 and arbitrary r≥0 over real closed
fields. This [stronger lower](../../lean/RKCert/ReviewedNative/PolynomialTrackingTerminalCubic.lean), including the Newton identities and terminal moment bridge, is verified in Lean 4.37.1. Compatibility rechecks on older versions are pending.

The [exact replay](picard-terminal-quadrature.py) solves the
rational orthogonality equations and checks real squarefree
roots using Sturm counts, including distinctness from all
exterior roots and zero. It succeeds for all 126 pairs
3≤p≤20, 0≤r≤6. For odd p with r=1, the only possible smaller
rule has a monic nodal polynomial determined by the square
shifted-moment system; exact root counts exclude it for p=3,5,
…,19 (for p=3 the Vandermonde bound already suffices). Together
the 36 terminal minima for p=3,…,20 and r=0,1 match the construction.
The all-order real existence argument and these finite rank/root
checks are not yet Lean-formalized. Sufficient exterior scales
in the replay can be large; the theorem is an exact algebraic
existence result, not a conditioning or practical efficiency claim.

## Noncommuting matrix damping and polynomial nonlinear residuals

An isospectral accuracy control separates the spectrum from the
effect of time-dependent eigendirections. With \(h=1/N\) and
\(\mathbf g(t)=(0,t^2/2)^\mathsf T\), consider
\[
\mathbf y'=\mathbf g'(t)+h^{-1}Z(t)(\mathbf y-\mathbf g(t)),\qquad
Z(t)=\begin{pmatrix}-1&t/2\\0&-1/2\end{pmatrix}.
\]
Compare with the frozen matrix \(Z(1)\). The two systems have
identical eigenvalues at every time; the symmetric parts have
Euclidean logarithmic norm at most −1/4 on the integration
interval. Nevertheless the six-stage fourth-order high-WSO
method of Appendix A.1 in [Biswas et al.](https://arxiv.org/pdf/2310.02817)
tracks the frozen control exactly while its varying-case
endpoint error is
\[
-\frac{23}{864}h^3\left(1-(3/8)^N\right)
\begin{pmatrix}1\\0\end{pmatrix}.
\]
The diagonal factors of the numerical homogeneous step are
\(3/8\) and \(233/384\). Its off-diagonal entry is
\((89/384)t+(517/3840)h\), so the infinity norm is at most
\(949/1280<1\) for \(0\le t,h\le1\). Consequently the loss
of accuracy is not a homogeneous numerical instability.

For the proof, put \(S(z)=(I-zA)^{-1}\) and
\(\mathbf q=A\mathbf c-\mathbf c^{\odot2}/2\).
The second component's quadratic stage defect is
\(h^2S(-1/2)\mathbf q\); weak stage order makes its output
zero. In the first component the constant-in-step part of
the off-diagonal coupling cancels by
\(\mathbf b^\mathsf T S(-1)S(-1/2)\mathbf q=0\).
The variation contributes
\[
\frac{h^3}{2}\mathbf b^\mathsf T S(-1)CS(-1/2)\mathbf q
=-\frac{115}{6912}h^3.
\]
Summing the scalar recurrence with amplification \(3/8\)
gives the displayed endpoint. All identities and actual stages
are replayed over the rationals, including homogeneous transfer
columns at nine (t,h) pairs. This is a scaled-stiff family, not
a claim about fixed-ODE convergence. It is an accuracy control,
not a proposed additional intrinsic stability measure.

**Vector and nonlinear tracking theorem.** The previous construction
works with any finite number of state components, without assuming
the matrix polynomial commutes at different times. In fact consider
a polynomial residual in the error
\[
\mathbf F'(X)+P(X,\mathbf Y-\mathbf F(X)),\qquad
P(X,\mathbf e)=\sum_{1\le |\alpha|\le d}
                   \mathbf a_\alpha(X)\mathbf e^\alpha,
\]
where the target has degree at most p and every coefficient
polynomial has degree at most r. Choose \(dp+r+1\) distinct
interpolation nodes including 0. The same integrated cardinal
construction has exactly ordinary order p and
\[
1+(p-1)(dp+r)
\]
stages. All integrations and interpolations act componentwise.
The Euler predictor leaves an error divisible by X², and the
truncated integral of the target derivative is exactly its
increment. Every residual monomial has at least one error
factor, so an error divisible by X^k produces a residual
divisible by X^k. Its degree is at most dp+r, and the truncated
primitive raises the vanishing degree by one. Induction gives
the same exact endpoint as in the scalar case. The coefficient
polynomials can have arbitrary amplitude. For d=1 this is
the arbitrary matrix-polynomial theorem at the original stage
count; compression of the terminal rule is unchanged if its
moment budget covers dp+r. No product of matrix coefficients
is interchanged.

The [replay](picard-vector-tracking.py) checks five rational
meshes for the isospectral pair, 32 matrix-polynomial endpoints
on each of the rational 25-stage and quadratic-field 23-stage
tableaux (including the transposed systems), 12 endpoints for a
dense noncommuting three-component quadratic matrix polynomial,
and nine nonlinear two-state endpoints for a 28-stage
fourth-order construction with d=2,r=1. These are genuine
cross-component and nonlinear residuals, not only scalar
parameter variants.

The [PolynomialTrackingVector module](../../lean/RKCert/ReviewedNative/PolynomialTrackingVector.lean)
formalizes the coordinatewise polynomial recurrence, preservation
of the vanishing-order filtration for arbitrary positive-degree
monomials, degree bounds, and the exact sampled endpoint theorem
for polynomial residuals and matrix polynomials. The
[vector audit](../../lean/AuditPolynomialTrackingVector.lean)
checks 14 principal statements. The [literal vector stage certificate](../../lean/RKCert/ReviewedNative/PolynomialTrackingVectorStep.lean) additionally verifies the actual coupled stage equations and their uniqueness, arbitrary stage folds and input-closed restrictions, exact ordinary order and the compressed terminal functional. The same tableau works for all trajectory and residual coefficients satisfying the degree and vanishing-filtration requirements. In particular, exists_vector_tracking gives 1+(p−1)M stages with M=dp+r for degree-d polynomial residuals and M=p+r for arbitrary matrix polynomials. The [23-stage instance](../../lean/RKCert/ReviewedNative/PolynomialTracking23.lean) now proves both the scalar and vector guarantees for the identical tableau. All audited statements pass Lean 4.34.1, 4.36.0 and 4.37.1.

### Same B-series, arbitrarily different coefficient sensitivity

The uniform accuracy invariants above do not control even the
condition number of the consistency equation. Fix any rational
donor grid of size \(M+1\) containing zero, and replace each node
\(x_i\) by \(\alpha x_i\), where \(\alpha>0\). Keep \(p,M\) fixed
and use the uncompressed construction (so the stage count is
constant). Every member of this family has the same stability
polynomial and the same B-series through order \(M+1\).

Indeed, write \(V_{ik}=x_i^k\), with columns \(k=0,\ldots,M\), and
let \(P\) be the truncated integration matrix
\(P_{k+1,k}=1/(k+1)\) for \(k<p\), zero elsewhere. If
\(D=\operatorname{diag}(1,\alpha,\ldots,\alpha^M)\), the new
Vandermonde matrix is \(VD\). Thus the stage integration matrix
is
\[
VDPD^{-1}V^{-1}=\alpha VPV^{-1}.
\]
The Euler predictor likewise scales by \(\alpha\); folding the
origin introduces no new coefficients. The whole strict
lower-triangular tableau matrix is therefore \(A_\alpha=\alpha A_1\).
By contrast, the output functional integrates over the *fixed*
unit interval. Its weights, before folding, are
\[
\mathbf b_\alpha^{\mathsf T}
=\sum_{k=0}^{p-1}\frac{\alpha^{-k}}{k+1}
\mathbf e_{k+1}^{\mathsf T}V^{-1}.
\]
These weights occupy distinct output columns after folding.
Since \(V^{-1}\) is invertible, its \(p\)-th row is nonzero.
Consequently
\[
\lim_{\alpha\downarrow0}
\alpha^{p-1}\|\mathbf b_\alpha\|_1
=\frac1p\|\mathbf e_p^{\mathsf T}V^{-1}\|_1>0,
\qquad
\|A_\alpha\|_\infty=\alpha\|A_1\|_\infty.
\]
The independent componentwise relative perturbation model
\(|\Delta b_i|\le u|b_i|\) has exactly
\[
\sup_{|\Delta b_i|\le u|b_i|}
|\boldsymbol\Delta\mathbf b^{\mathsf T}\mathbf1|
=u\|\mathbf b\|_1.
\]
The upper bound is the triangle inequality; equality is obtained
by taking every perturbation positive at its allowed magnitude.
This is also the exact normalized one-step output sensitivity
on the constant scalar field \(y'=1\), with the stage evaluations
held exact. It says nothing about a particular nearest-even
storage error attaining its worst case. Thus one can make
the stage-matrix norm tend to zero while consistency sensitivity
tends to infinity, at fixed width and with identical B-series
through the certified grades. An accuracy score depending only
on those grades or on the stability polynomial cannot distinguish
this family. The same applies to a score increasing solely with
the stage-matrix norm.

**Controlled numerical comparison.** The reproducible
[equal-series experiment](equal-series-roundoff.py) constructs
five 25-stage, order-five tableaux with seven rational donors:
centered half-integers, centered integers, a uniform unit-interval
grid, the first grid scaled by 1/16, and six nodes clustered
near 1 together with 0. It checks 425 elementary weights exactly
(all trees through order seven for each tableau) and 54 exact
matrix-rescaling identities for orders 2–7. The five tableaux
are not independent method pedigrees, and their grade-eight
weights need not agree.

We compare 240 executions on eight illustrative rational ODE
forms (decay, oscillator, logistic, predator-prey, forced linear,
damped oscillator, Brusselator, Riccati), at 16 and 64 steps
over the unit interval and binary significand precisions
11, 24 and 53, with nearest-even rounding and unbounded
exponents. For each, the mathematical paths on intended and
exactly rounded stored coefficients were independently advanced
at 224 and 272 bits. Successful reference endpoints differed by at
most 9.23e-56 in infinity norm; this is a numerical check, not an
interval enclosure. All paths start from the same exact dyadic
initial data. Stage clocks are exact row sums rounded once to
working precision. The direct sequential Butcher implementation
rounds ordinary operations at that precision. No true-solution
oracle is needed: coefficient error is stored minus intended,
arithmetic error is native minus stored, and combined error is
native minus intended. These do not include truncation error.
A nonfinite value or a state exceeding 2^100 stops execution;
this is a failure guard, not an estimate of error magnitude.

| Donor grid | Output L1 | Max absolute row sum | Median combined endpoint error (53 bits) |
|---|---:|---:|---:|
| Centered | 1.263 | 14.96 | 1.30e-16 |
| Integer | 1.312 | 29.92 | 1.05e-16 |
| Unit interval | 1480.47 | 1480.47 | 1.43e-14 |
| Near origin | 231986.30 | 0.935 | 1.19e-12 |
| Clustered | 5948086.71 | 14229847.72 | 8.49e-6 |

At 24 bits the near-origin median is 7.49e-4 versus 5.46e-8 for
the centered grid; all sixteen clustered runs trigger the
failure guard. At 11 bits five near-origin and sixteen clustered
runs trigger the guard. At 53 bits all finish. The near-origin
grid has the smallest stage-matrix norm and a median error
roughly 9,100 times the centered grid's, exactly the kind of
counterexample suggested by the scaling proof.

Within each matched ODE/step-count group, the median Spearman
rank correlation of output L1 with combined error at
11/24/53 bits is 0.800/0.974/0.937; the corresponding
stage-matrix row-norm correlations are -0.316/-0.200/0.359.
These ranks exclude failures (not assign them finite errors)
and involve only four or five grids per comparison; ties or
fewer than three successful grids are treated as in the script.
Output L2, absolute stored weight displacement, and consistency
leakage yield essentially the same ordering here, so this
controlled experiment cannot select among those scores. The
full [per-run results](equal-series-roundoff.json) preserve
the separate signed-path channel *magnitudes* and failure flags
(null when unavailable). The deliberately bad grids isolate a
mechanism; this is not a general performance ranking or new
ODE census. Both the exact sensitivity theorem and the
experiment support retaining output-weight cancellation as an
additional tableau characteristic, distinct from principal error
and absolute stability.
