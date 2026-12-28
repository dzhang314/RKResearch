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
