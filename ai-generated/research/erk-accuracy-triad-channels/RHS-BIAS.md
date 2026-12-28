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
