# Exact affine envelope for unrestricted normed spaces versus Euclidean spaces

For any real scalar power series \(F(z)=\sum_{k\ge0}c_kz^k\) absolutely convergent on \(|z|\le\rho\), the supremum of \(\|F(Z)\|\) over all finite-dimensional real normed spaces and operators \(\|Z\|\le\rho\) is
\[
\sum_{k\ge0}|c_k|\rho^k.
\tag{21}
\]
The triangle inequality proves the upper bound. For each N use an \(\ell^1\) space of dimension N+1 with basis e_0,...,e_N and nilpotent shift Z e_j=ρ e_{j+1} (j<N), Z e_N=0. Its induced norm is ρ, and \(F(Z)e_0=\sum_{k=0}^N c_k\rho^k e_k\), of norm precisely the partial sum. Monotone convergence proves sharpness; one finite dimension need not attain the infinite sum.

In Euclidean norm the corresponding exact supremum is instead \(\max_{|z|\le\rho}|F(z)|\) by the preceding finite unitary dilation and real complex-scalar witness. For the affine exact-displacement quotient \(F(z)=(R(z)-e^z)/(e^z-1)\), analytic for ρ<2π with the zero at origin removed, both operator results are exact relative-to-displacement minimax theorems in their respective norm classes. The substitution \(w=\phi_1(Z)v\), \(\phi_1(z)=(e^z-1)/z\), is invertible; the quotient is homogeneous in initial slope v, so requiring \(\|v\|=1\) leaves the supremum unchanged.

The two norms can differ strictly even for forward Euler. With R(z)=1+z, the displacement quotient is
\[
F(z)=\frac{z}{e^z-1}-1=-\frac z2+\frac{z^2}{12}-\frac{z^4}{720}+\cdots .
\]
For any 0<ρ<2π, equality of the disk maximum and (21) would require |z|=ρ and every nonzero Taylor term to have the same complex argument (equality in the absolutely convergent triangle inequality). Aligning the degree-one and degree-two terms forces z negative real; then the degree-four term points oppositely. Hence the Euclidean disk maximum is strictly less than the unrestricted normed-space coefficient L1 sum at every such positive ρ. No stochastic or application-distribution assumption is involved.

For the affine absolute error of a unit initial slope, the same proof applies to \(h(R(Z)-e^Z)/Z\), interpreted via its Taylor series. At h=ρ, Euclidean sharpness equals the previous absolute disk error envelope (on the circle division by z and multiplication by ρ cancel), while the all-normed supremum is the corresponding absolute coefficient sum. This is a useful exactly soluble subcase of the nonlinear jet theorem and explains why the choice of state norm cannot be omitted.
