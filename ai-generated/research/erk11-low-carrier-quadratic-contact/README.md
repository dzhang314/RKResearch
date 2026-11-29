# Quadratic clean/virtual contact is impossible in the five-carrier chart

**Result.** The genuinely quadratic maximal all-live nonhalf
\(N=5\) Jacobi chart has no real tableau in which a physical clean
clock coincides with a root of \(Q\). The proof uses separate
one-axis tests, not the two-by-two adjugate gate at its rank drop.
It does not exclude the genuine-quadratic all-active sibling.
The overall real ERK11 interval remains 17–18 stages.

## 1. Physical contact leaves a single active residue in the tests

Use the [five-carrier Jacobi schedule](../ERK11-LOW-CARRIER-CLEAN-JACOBI-SCHEDULE.md)
and [two-ended shared-residue construction](../erk11-nonhalf-low-carrier-two-ended/README.md).
The seven literal clean labels \(0,1,\theta\) and four further
nonendpoint labels are distinct. The origin, \(\theta\), and 1 are
active, and at least four of the five early clean labels are active.
An inactive early clean label \(\alpha\) is therefore unique.
In the real genuine-quadratic chart the two roots of \(Q\) are simple
and real: in the normalized tail variable \(Z\),
\(\int_0^1 Z[2(t-2)Z^2+3Z-t]dZ=0\) and the integrand is not
identically zero, so the quadratic has an interior simple
sign-changing root. Its other root \(\beta\) cannot be an actual
clean label, for that would leave fewer than four active prefix
labels and neither late label is inactive.

Let \(r,s\) be the first and second nonzero active early clean
labels in physical order and \(u\) the last active early clean label.
These and \(\theta,\alpha\) exhaust the nonendpoint clean labels,
regardless of the physical position of the inactive clean row.
Continue \(I_j(x)=\int_0^x X^jQ(X)dX,\ J_j=I_j(1)-I_j\).
The actual \(f=A(C^2U)-I_2(C)\) and
\(g=A^*(C^2U)-J_2(C)\) give the same weighted carrier residue
direction, up to separate scalar factors, as in the two-ended
packet. For \(g\), annihilation of \(E_5\) uses only the paid
six-plus-four forward pairing, not reverse order.

For monic clean hull \(H_7\), set
\(K(X)=\int_0^1[H_7(Z)-H_7(X)]/(Z-X)dZ\).
Then \(b_iH_7'(x_i)=K(x_i)\).
The paid degree-five tests
\(H_7/(X(X-i))\), \(i=r,s\), have zero at \(\alpha\);
the same holds for \(H_7/((X-1)(X-j))\), \(j=\theta,u\).
Their only virtual response is at \(\beta\).
The actual boundary residual values are
\[
\begin{aligned}
 f(r)&=-I_2(r), & f(s)&=rI_1(s)-I_2(s),\\
 g(\theta)&=J_0(\theta)-J_2(\theta),&
 g(u)&=(1+\theta)J_1(u)-\theta J_0(u)-J_2(u).
\end{aligned}
\]
The clean singleton support of these Lagrange numerators
and the one remaining virtual point imply the two equations
\[
\begin{aligned}
 (\beta-r)K(r)f(r)/r&=(\beta-s)K(s)f(s)/s,\\
 (\beta-\theta)K(\theta)g(\theta)/(\theta-1)
   &= (\beta-u)K(u)g(u)/(u-1).
\end{aligned}
\]
In a given row neither the unknown common residue amplitude nor
a two-axis determinant is divided out. For the polynomial
implementation use \(q_2(\beta-x)=-q_1-q_2(\alpha+x)\)
and multiply each equation by the live \(q_2\), removing \(\beta\).

## 2. Guarded exact elimination

The earliest \(I_1(r)=0\) fixes \(t=n/d\) with
\(d=6r^2-16r+12-6y^2\),
\(n=2(6r^2-16r+12)+6y(2r-3)\).
The zero-pivot case \(r=y=3/4\) is impossible by the exact Jacobi
cross from the two-ended packet.
Rescale to the polynomial model
\[
 \widetilde Q=(d/y)Q=12(2r+2y-3)(1-X)^2+3d(1-X)-ny .
\]
The one-axis equalities are homogeneous in this scaling.
Their apparent right-side divisions by \(i\ne0\) and \(j-1\ne0\)
are also polynomially exact because the corresponding primitives
vanish at 0 or 1.

The unnormalized Jacobi polynomial
\(J_r(X)=R_4(r)R_5(X)-R_5(r)R_4(X)\)
has leading term \(D=132R_4(r)\ne0\): consecutive \(R_4,R_5\)
are coprime and \(r\) is an actual Jacobi root.
Its other four roots are \(\theta,s,u,\alpha\).
The ordered-root cover successively deflates the known root \(r\),
adjoins \(\theta\) in the quartic, \(s\) in the remaining cubic,
and \(u\) in the remaining quadratic. The last root \(\alpha\)
is obtained by the trace. All reductions are in the rational
coefficient ring with only powers of \(D\) inverted.
At a finite candidate any root-order specialization must make
the successive padded resultants vanish; a drop in the other
polynomial's leading degree does not lose a true common root.

The exact projected numerators of \(\widetilde Q(\alpha)=0\),
the forward one-axis condition, and the backward condition have
degrees 204, 588, 660. Either one-axis numerator has gcd with
the contact numerator equal, up to rational scalar, to
\(R_4(r)^{15}\). This cannot vanish at an actual Jacobi-labelled
\(r\). No real contact chart remains. The same field argument
applies if the two roots of \(Q\) are distinct in another
characteristic-zero field.

Run `python replay.py` with `python-flint==0.9.0` and assertions
active. The stock Lean file verifies the cleared one-axis
coefficient kernels, not the exact resultant implementation.
