# Exact asymmetric arm ingress for the local-D1 double-center fold

This is a real scalar/causal-prefix ingredient, **not** a new
tableau or an order assertion. It changes the symmetric arm set
excluded by the [regular](../dirk14-seven-old-moving-center-regular-cap/README.md)
and [singular](../dirk14-seven-old-moving-center-singular-cap/README.md)
proofs. Keep both physical centers and the late live origin,
both raw zero-mass helpers, and the same old bank. In the centered
reverse variable \(U=2(1-c)-1\), keep the first pair
\(U=\pm\sqrt a\), but use an arbitrary monic sextic \(P(U)\) on
the six arms between the centers, no longer an even polynomial.

## Fourth contact with all three genuine scalar moments

Let the signed first arm be \(r\), \(P(U)=(U-r)Q_5(U)\), and
\(W(U)=U(U^2-1)(U^2-a)\). The distinct scalar hull \(H=W P\) has
degree eleven. Exactness on degree thirteen is equivalent to
the three equations \(I(U^j H)=0,\ j=0,1,2\), where \(I\) is the
normalized integral on \([-1,1]\). No parity equation can be
omitted in this asymmetric chart.

For the same true \(Z_7\) inputs
\(z_0=(1-U^2)U(U^2-a)\), \(z_1=Uz_0\), the target is
\(I((J[UQ_5])(z_1-rz_0))=0\) by the genuine fourth-row
causality argument. The boundary term in integration by parts
gives the fourth linear test
\[
 I\big(U Q_5(U)[m-UJ_1(U^2)+rJ_0(U^2)]\big)=0
\]
with \(m=I(z_1)\) and the two normalized primitive polynomials
\(J_0,J_1\) in the regular cap. Thus at fixed \(a,r\) these are
four affine equations on the five nonleading coefficients
of \(Q_5\).

Set \(a=3/7\) and take the smaller positive root \(r\) of
\(143r^4-126r^2+15\), isolated in a rational bracket.
Start with the symmetric quotient
\[
 Q_{5,0}=(U+r)\left(U^4+(r^2-15/13)U^2+(30-39r^2)/143\right).
\]
The replay checks all four actual linear equations on this
seed and finds rank four for their coefficient matrix.
Let \(B\) be its one-dimensional null direction, with its free
coordinate set to one. The literal choice
\(Q_5=Q_{5,0}+B/500000\) gives a **non-even** \(P\).
Rational signs with the declared real quartic root give five
simple proper roots of \(Q_5\) in disjoint brackets; \(r\) is
the sixth. Exact gcds with the helper and old site polynomials
guard all unintended coincidences. The full hull has simple
roots and its integral divided-difference weight numerator
is coprime to it. Thus all eleven scalar weights are live,
degree thirteen is exact, and the actual fourth-contact
moment is exact.

Also \(\gcd(B,Q_5)=1\). One may choose any remaining arm as
the last physical arm and replace the free \(Q_5\) coefficient
by its signed clock \(\ell\), with a live pivot. Equivalently
\(P=(U-r)(U-\ell)Q_4\) and the four linear tests solve for the
monic quartic coefficients. This leaves the **three genuine
scalar controls \(a,r,\ell\)** without a separate nonlinear
choice of the last root.

## Actual support calculation and the remaining three scalar tests

Let \(\Theta(u)=I(H(V)/(V-u))\) for an arm \(u\), where the
argument \(V\) is integrated. Let \(Jz_j\) be the primitive
from \(-1\), \(\tau_j=Jz_j(1)\), and at an arm set
\[
 A_j(u)=I\!\left(V\frac{P(V)-P(u)}{V-u}\,
             [\tau_j-Jz_j(V)]\right).
\]
Then the supported output \(Y_j=2Nz_j\) would have weighted
arm entry \(A_j(u)/(uP'(u))\). The corresponding later-center
numerator is
\(\kappa_j=I(P(V)[\tau_j-Jz_j(V)])/P(0)\). These formulas are
just the actual seven-site cardinals followed by integration
by parts. They do not require any arm symmetry.

For pooled proper density \(\lambda+\beta U\), both supported
tests and their first \(U\)-paddings give a four-by-two matrix.
The coefficient at row \(j,k\) and column \(m\) is
\([U^5]\big(U^{k+m}A_j(U)/(U\Theta(U))\bmod P(U)\big)\)
for \(j,k,m\in\{0,1\}\). This is the true simple-root
leading-coefficient identity, so no radical expression for
the five other arms is necessary. The right side for \(h\)
is \(\kappa_j/8\) for \(k=0\), zero for \(k=1\); for \(D_2\)
it is \(5/6\) times that, from the actual first reverse
proper center. The live mass split cancels.

At the above exact scalar example this support system has
ranks 2/3 and **does not** give a physical high fit. On a
moving rank-two chart the two remaining augmented equations
are genuine tests. If they pass, the same physical column
argument as in the regular cap derives
\(D_2=(5/6)h+(1/2)d\). The last arm must then satisfy the
third genuine scalar test, the undivided ratio
\[
 8(3\ell+2)(\lambda+\beta\ell)
      -(\ell+1)^2(\ell-2)\Theta(\ell)=0.
\]
Even passing these three gates would still leave the actual
remaining row/adjoint actions and original order-eleven or
order-twelve closure to verify. No root of the three gates
is asserted here.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
