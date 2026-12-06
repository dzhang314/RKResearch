# Asymptotic adaptive work from the signed principal local defect

Let a smooth autonomous ODE have exact flow \(\boldsymbol\varphi_h\),
and let an exact order-\(p\) RK method have the local expansion
\[
\boldsymbol\Psi_h(\mathbf y)-\boldsymbol\varphi_h(\mathbf y)
=h^{p+1}\mathbf d(\mathbf y)+O(h^{p+2}).
\]
Assume the expansion is locally uniform along the exact trajectory,
the field and defect coefficient are sufficiently smooth, the selected
physical RMS norm of \(\mathbf d\) is bounded away from zero on
the trajectory, and the solution remains in its smooth domain. A
nonautonomous ODE can instead be represented by the autonomous extension
with a clock component; measure only its physical components here.

One full step and two successive half steps have leading local defects
\(h^{p+1}\mathbf d\) and \(2^{-p}h^{p+1}\mathbf d\), respectively.
This follows by composing the two half-step expansions: the exact
flow derivative is the identity plus \(O(h)\), and evaluating
the coefficient at the intermediate state changes it by \(O(h)\).
Hence the usual step-doubling estimate is
\[
e(\mathbf y,h)
=2^{-p}h^{p+1}\|\mathbf d(\mathbf y)\|_{\mathrm{RMS}}
\bigl(1+O(h)\bigr).
\]
The nonvanishing assumption is important to make the multiplicative
remainder uniform; this is not an assertion about accidental
pointwise cancellation or a general error upper bound.

An ideal continuous I controller with safety factor \(\eta\in(0,1)\)
and absolute tolerance \(\tau\) requests
\[
h_{n+1}=\eta h_n\left(\frac{\tau}{e(\mathbf y_n,h_n)}\right)^{1/(p+1)}
=\eta\tau^{1/(p+1)}
\left(\frac{\|\mathbf d(\mathbf y_n)\|_{\mathrm{RMS}}}{2^p}\right)^{-1/(p+1)}
\bigl(1+O(h_n)\bigr).
\]
Once the steps are small, evaluating the desired step at the previous
state rather than the next state changes the relative size by \(O(h_n)\).
Convergence of the accepted order-\(p\) two-half-step maps as the mesh
is refined allows substitution of the true trajectory in the limit.

Assume that initialization, clipping and rejections make a negligible
contribution to the leading step count. In particular, sufficiently
small unclamped steps in a smooth nonvanishing regime have
\(e/\tau\to\eta^{p+1}<1\); transient rejections need not persist.
On a fixed positive horizon \(T\), summing the approximate relation
between \(h_n\) and \(\tau\) is a Riemann sum. The number of accepted
steps consequently satisfies
\[
\lim_{\tau\downarrow0}\tau^{1/(p+1)}N_{\mathrm{accepted}}(\tau)
=\eta^{-1}\int_0^T
\left(\frac{\|\mathbf d(\mathbf y(t))\|_{\mathrm{RMS}}}{2^p}\right)^{1/(p+1)}dt.
\]
If the method uses \(s\) stages and full/first-half share the initial
slope, each ordinary trial requires \(3s-1\) RHS evaluations. The
leading **work prediction** is therefore
\[
\frac{3s-1}{\eta\,\tau^{1/(p+1)}}\int_0^T
\left(\frac{\|\mathbf d(\mathbf y(t))\|_{\mathrm{RMS}}}{2^p}\right)^{1/(p+1)}dt.
\]
This is the predeclared prediction in the new held-out experiment.
We test it at finite tolerances, count rejected and partial work,
and preserve failures. A fixed tick lattice, finite precision,
guard/cap, zero principal defects, instability, persistent rejection,
or controller with another law can invalidate the asymptotic prediction
or its regime. The integral is **problem- and controller-conditioned**;
it is not a new universal intrinsic score for a tableau.

The signed principal local coefficient is the contraction of the
conventional signed principal B-series coefficients with their
elementary differentials. It can also be obtained as the coefficient
of \(h^{p+1}\) in the formal RK output minus the true Taylor expansion,
using truncated polynomial arithmetic through the desired degree.
This second calculation is particularly useful at high orders because
it does not enumerate all rooted trees of that order.

## Propagating the signed global error (secondary analysis)

Under the same asymptotic assumptions, let \(J(t)\) be the Jacobian
of the ODE evaluated along the true trajectory and let
\(M(T,t)\) be its variational propagator from time \(t\) to \(T\).
The local accepted two-half-step defect is
\(2^{-p}h^{p+1}\mathbf d\) to leading order. Summing the propagated
local defects gives a Riemann sum with integrand
\(2^{-p}h(t)^p M(T,t)\mathbf d(\mathbf y(t))\).
Substitution of the adaptive step law proves the leading normalized
endpoint error formula
\[
\lim_{\tau\downarrow0}\frac{\mathbf y_{\rm RK}(T)-\mathbf y(T)}
  {\tau^{p/(p+1)}}=
\eta^p 2^{-p/(p+1)}\int_0^T
  M(T,t)\frac{\mathbf d(\mathbf y(t))}
  {\|\mathbf d(\mathbf y(t))\|_{\rm RMS}^{p/(p+1)}}\,dt.
\]
In this formula the last clipped step and initialization contribute
only lower-order terms; assume smoothness, convergence and the stated
controller regime. For a nonautonomous field use its physical
variational equation along the exact time trajectory; an exact
consistent RK map has zero local clock defect. The source in that
linear inhomogeneous equation is signed, so cancellations in the
propagated global error can be substantial. This is not equivalent
to summing local error magnitudes.

The exploratory analysis of the same frozen holdout solves the
inhomogeneous variational equation using the already sampled exact
path and signed principal coefficients. It uses two independent mesh
resolutions of ordinary RK4 on this *linear* equation, not additional
trajectories of the original problems. It provides a finite-tolerance
diagnostic of the role of leading signed error and its limitations;
there is no claim that the quadrature is a rigorous global-error
enclosure or that the leading coefficient dominates at every tested
step size.
