# Twenty scalar continuation charts when the forward defect vanishes

**Result.** In the asymmetric seven-distinct active-clean \(N=10\)
nonhalf chart, the scalar subcase where the specific forward residual
\(f=A(C^2U)-I_2(C)\) is zero in the effective quotient has at most
**twenty** real width/chronology candidates. This is an exact
finite continuation, not a proof that any corresponds to an RK tableau,
and not an exclusion of this whole subcase. All twenty pass the simple
inertia and origin tests described below. The general asymmetric
chart, other one-repeat charts, and the 17–18 bound remain open.

## 1. An origin–adjoint Gram gate that does not use that particular \(f\)

Use the [physical carrier quotient](../erk11-nonhalf-five-clean-carrier-quotient/README.md)
and the [seven-site square construction](../erk11-nonhalf-five-clean-square/README.md).
The real effective space has seven physical clean coordinates plus
two virtual coordinates, all with live weights. The scalar
space \(P_5\) is positive of dimension six. Its orthogonal complement
\(V\) is nondegenerate of dimension three and contains the intrinsic
nonzero null line \(F_5/W\), where \(W=\delta K[X]_{\le3}\).
Every vector of that line has zero physical origin coordinate,
by actual strict explicitness.

Let \(v_0\) be the orthogonal projection of the literal physical
origin coordinate vector to \(V\), and write \(b_0\) for that
physical weight. Its norm is \(b_0(1-36b_0)\) from the reproducing
kernel of \(P_5\); for any \(g\in V\), \(\langle v_0,g\rangle_b=b_0g(0)\).

Use the actual \(g=A^*(C^2U)-J_2(C)\), with
\(I_j(x)=\int_0^x z^jQ(z)\,dz,\ J_j=I_j(1)-I_j\).
For every \(w\in E_5\), the mixed \(\langle Aw,C^2U\rangle_b\)
is paid by grades six plus four, and exchanging the scalar
integrals proves \(g\perp E_5\), as in the
[symmetric mixed proof](../erk11-nonhalf-five-clean-symmetric-exclusion/README.md).
The four pairings with \(\delta C^j\), \(j=0,\ldots,3\), also
give a degree-at-most-five actual carrier trace, allowing \(g\)
to descend to the effective quotient. No reverse order and no
vanishing of the \(g\)-square are assumed.

Both \(v_0\) and \(g\) lie in the orthogonal plane of the
intrinsic null line in \(V\). If independent they span
that plane, whose radical is this line; if dependent their
Gram determinant is also zero. Thus
\[
 (1-36b_0)\langle g,g\rangle_b-b_0 g(0)^2=0. \tag{*}
\]
We divided only by the live physical \(b_0\).
If \(V\) has signature \((2,1)\), \(g\) and \(v_0\)
must have nonnegative norms (a null orthogonal plane).
If \(V\) has signature \((1,2)\), their norms are nonpositive.
These tests remain necessary even when the computed forward
profile \(f\) is zero: the intrinsic null line still exists.

## 2. The special forward shape and the real conic

The chronological actual clean clocks are \(0,r,s,u,v,\theta,1\),
seven distinct active labels, with \(\theta=1-y\).
In this subcase the chosen \(f\) is zero in the effective quotient.
At the first three physically clean rows its values are
\(0,-I_2(r),r I_1(s)-I_2(s)\).
Thus with \(I_1(r)=0\) from the actual earliest grade-four primitive,
one obtains \(I_2(r)=0\). The same two cleared coefficient equations
as in the [early-repeat proof](../erk11-nonhalf-five-clean-early-repeat/README.md)
allow the model to be rescaled to
\[
                  Q(X)=X^2-\frac65 r X+\frac3{10}r^2,\qquad s=3r/4 .
\]
The original profile must genuinely be quadratic, since the two
primitive equations would otherwise make it zero. Conversely these
two actual zero values make the degree-two clean defect numerator
zero (it has three distinct roots \(0,r,s\)), and then both virtual
values zero by the exact two pure scalar reads.

The reflected tail moment \(\int_\theta^1(1-X)Q(X)dX=0\)
gives
\[
 M=15y^2+(24r-40)y+9r^2-36r+30=0.
\]
Set \(k=15(r+y)-10\). The conic gives
\(k(6r+20-k)=150\), so \(k\ne0\), and
\[
                  r=(k+150/k-20)/6,\qquad y=4-k/10-25/k .
\]
This captures both real sheets without any sign choice.
The original \(t\) can be recovered as \(2+15y/[2(6r-10)]\);
\(6r-10\ne0\) follows from the original linear coefficient
and \(y\ne0\). The conic then also matches the original constant
coefficient, by evaluating the scaled profile at \(X=1\).

Let \(B=X(X-1)(X-\theta)(X-r)(X-3r/4)\) and
\(m_j=\int_0^1 X^j Q(X)B(X)dX\).
The selector hull on seven labels is paid with degrees nine
and ten for the tests 1 and \(X\), giving
\[
 m_{j+2}-\sigma m_{j+1}+\tau m_j=0\quad(j=0,1),
 \qquad \sigma=u+v,\quad\tau=uv .
\]
Thus
\[
 D=m_0m_2-m_1^2,\quad S=m_0m_3-m_1m_2,\quad T=m_1m_3-m_2^2,\qquad
 D\sigma=S,\quad D\tau=T.
\]
The exact rational functions of \(k\) have numerators of degree 20
and common gcd 1, so the apparent \(D=0\) chart is impossible and
the reconstruction is legitimate. This is not the earlier
\(t\)-coefficient pivot; the parametrization did not divide by it.

## 3. Rational projection of the Gram gate

Let \(F_9=Q B(X)(X^2-\sigma X+\tau)\), monic of degree nine,
with the seven physical clean and two virtual nodes as roots.
For every effective node \(x\) its weight \(w_x\) obeys
\[
 w_x F_9'(x)=K(x),\qquad
 K(X)=\int_0^1 \frac{F_9(z)-F_9(X)}{z-X}\,dz ,
\]
the Lagrange weight formula using exact ordinary scalar moments
through degree eight. At every allowed real width \(F_9\) has
simple roots and the weights are nonzero, so \(F_9,K\) are
coprime. The symbolic inverse \(K^{-1}\bmod F_9\) exists at
each actual width: in the monic polynomial quotient, compute it by
the invertible multiplication matrix of \(K\). By Cramer's rule,
the reduced rational inverse is regular whenever that matrix
is invertible and the input coefficients are defined. Thus
an incidental Euclidean pivot can drop after specialization
without causing a lost branch. The exact replay verifies the
computed multiplication identity.

As in the mixed packet, \(g\) has degree-two weighted barycentric
numerator \(R_g\) across all nine nodes, and \(g(x)=R_g(x)/K(x)\).
The last three *actual* clean row values are
\[
 g(1)=0,\quad
 g(\theta)=J_0(\theta)-J_2(\theta),\quad
 g(v)=(1+\theta)J_1(v)-\theta J_0(v)-J_2(v).
\]
They determine \(R_g=(1-X)(A+B'(X-\theta))\), using the two
live denominators \(1-v,v-\theta\) (and \(1-\theta=y\)).
The barycentric read is justified on physical clean nodes by
the four \(g\)-pairings with \(UX^j\); the two virtual nodes
then satisfy the same formula by the two pure scalar moments.
For the square,
\(\langle g,g\rangle_b=\sum_x R_g(x)^2/[K(x)F_9'(x)]\)
is the top degree-eight coefficient of
\((R_g^2/K)\bmod F_9\). Also \(b_0=K(0)/F_9'(0)\) and
\(g(0)=R_g(0)/K(0)\), both divisions guarded by the active
ordinary weights and the distinct nodes.

Working over \(\mathbb Q(k)[v]/(v^2-\sigma v+\tau)\) turns
(*) into \(E_0(k)+E_1(k)v=0\). Multiplying by its conjugate
gives \(E_0^2+\sigma E_0 E_1+\tau E_1^2=0\), a necessary
equation regardless of a specialized leading coefficient
being zero. The inverses in this quadratic algebra involve only
the norms of \(1-v\) and \(v-\theta\), both nonzero by distinctness
of the two physical \(u,v\) labels from \(1,\theta\).
The projected rational function in \(k\) has irreducible numerator
degree 276 and denominator degree 264.

## 4. Certified real census and limitation

The replay isolates all 276 complex roots of that exact numerator
with directed enclosures, checks pairwise disjointness and strict
imaginary signs for nonreal roots, and finds exactly 20 real
roots. For every real root the two real roots of
\(v^2-\sigma v+\tau\) are distinct, all active scalar guards
and effective weights are live, and one chronological choice
of \(v\) has a strictly nonzero Gram determinant. Since the exact
norm is zero, the other is the unique possible choice.
It passes the basic one/two-negative inertia and both origin
and adjoint norm signs. The receipt lists all twenty.
The calculation is a classification of a necessary scalar width
system; it does not attempt reconstruction of the carrier clocks
or remaining rooted conditions, and does not establish existence.

Run `python replay.py` with `python-flint==0.9.0` and assertions
active; `projection.py` alone verifies the rational elimination
without isolating roots. Stock Lean checks three cleared scalar
cores, not the full signature argument or root isolation.
