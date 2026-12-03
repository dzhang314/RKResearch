# Original rank-seven chart: blind rank four, six contrasts and eight output pools

Let an original strictly explicit 25-stage tableau have ordinary
order sixteen over characteristic zero or \(103\). Assume
\(f_7=7,f_8=10\) for original pure ranks at rooted grade
(size minus one), exactly seven numerical reflected seed
labels, and original nonorigin compensated blind rank four.
Use \(c=A\mathbf1,\ y=1-c,\ d=2A^{\mathsf T}(yb)-y^2b\).
Suppose the actual quartic generator has six numerical
contrasts and the signed \(yb\)-weights have exactly eight
nonzero numerical pools. This chart is impossible.
It does not exclude the possible nine-pool cell, or give a
general width-25 bound.

## 1. Original support and the only ungridded origin

The [lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(f_5=5,f_6=6\), the live zero-seed unit-clock terminal
and full original grade-eight band. The actual positive fifth
fit gives the genuine degree-\((4,3)\) pair \((Q,P)\) and
contrast \(V=ybQ(y)-dP(y)\).
Seven separately zero signed seed pools give at least
fourteen original seed rows. The count
\(14+4+6+1=25\), including the terminal, is exact;
hence there are fourteen physical seed rows, six distinct
physical contrasts, and origin seed or actual contrast.

Every contrast label gives a nonzero \(yb\) pool: there is
one off-seed contributor, and any seed contribution at
the same numerical label sums to zero by \(Q\ne0\) there
and the actual seed relation with its zero \(d\)-pool.
Thus the eight pooled labels are the six contrast labels
and two different seed-only labels. The latter are roots
of \(Q\) by the same seed-pool test.
If reflected label one is among the eight pools, their
hull is \((Y-1)D(Y)\) for the monic degree-seven Jacobi
polynomial \(D\) with weight \(Y(1-Y)\): use all seven
original paid \(yb\) moments after taking out \(Y-1\).
The six-contrast nodal factor and three pure reverse ports
then fit the
[previous exact fixed-grid tests](../erk16-width25-seven-seeds-eighth-trace-grid/README.md),
Sections 2–3. Those scalar checks apply here to either
origin case without an additional rank-eight assumption.

Otherwise the origin is seed, so \(Q(1)=0\) by its actual
pure value. Write \(Q=(1-Y)L\) with \(L\ne0\) of degree at
most three. The two seed-only pool labels are distinct
from \(1\), so both divide \(L\). Let \(\Psi\) be the
monic hull of the eight actual numerical pools, all
nonzero and distinct from \(1\). Its weight-\(Y\) moments
through degree six vanish by the original paid order.
Thus it lies in the span of the monic Jacobi polynomials
\(A=J_8\), \(B=J_7\) for weight \(Y\).
For these test polynomials use the \(n\)th derivative of
\(Y^{n+1}(1-Y)^n\) divided by \(Y\), made monic.
The Rodrigues moments and independence by degree give
the two-dimensional span, using the \(Y\)-weighted
Cauchy Gram through degree six. All required coefficients
are rational, integral at \(103\); the replay checks the
adjacent polynomials are coprime in both domains.

## 2. Three true reverse tests and the small hull relation

Let \(a,b\) be the reflected clocks of the latest and
the prior distinct physical contrast. Then
\(a,b\notin\{0,1\}\) and \(a\ne b\). Use the
[full grade-eight physical reverse identity](../erk16-paid-physical-weak-ingress/README.md),
Section 3, on the true \(Q,P,V\): it gives the two last
unmasked tests and the prior \(Y-a\) masked test.
The original degree bounds are \((4,3)\). Substituting
only the scalar identity \(Q=(1-Y)L\) yields
\[
 I_{0,a}(Y(1-Y)L)=I_{0,a}(Y^2(1-Y)L)
                 =I_{0,b}(Y(Y-a)(1-Y)L)=0 .
\]
The division never claims new original weighted support
or puts a contribution on a repeated physical seed at \(1\).

Put \(r=b/a\) and use the coefficient vector of \(L(aX)\).
The three scaled local rows are those of the
[reverse-only root-one scalar matrix](../erk16-width25-five-contrast-root-one-reverse-only/README.md),
Section 1. Its signed cofactors have exact factor \((r-1)^2\),
which is nonzero at the actual pair. After dividing it
and multiplying coefficient \(k\) by \(a^{3-k}\),
the polynomial \(L^\sharp\) represents the true \(L\)
if local rank is three and vanishes at lower rank.

Since \(a\) is an actual root of the monic hull in the
span \(A,B\), \(B(a)\ne0\) by adjacent coprimality.
Define
\[
                   W(Y)=\frac{B(a)A(Y)-A(a)B(Y)}{Y-a}.
\]
This divided difference is polynomial and \(W\) is
proportional to \(\Psi/(Y-a)\) at an actual solution.
In particular \(\nu(a,r)=W(ar)=0\).
Both distinct seed-only labels are roots of \(W\)
and of the true \(L\). Thus the constant and linear
coefficients \(R_0,R_1\) in \(T\) of
\(\operatorname{Res}_Y(W,L^\sharp+T)\) vanish:
at full local rank use the root product of \(W\);
when the cofactor vanishes the same necessary equations
hold automatically. The replay uses eight exact
interpolation values to extract the coefficient
of \(T\), since its degree is at most seven.

The original six-contrast hull \(Z_6\) gives five
global moments \(I_{0,1}(Y(1-Y)L Z_6 Y^j)=0\)
for \(0\le j\le4\), by the true multipliers of degree
at most ten on \(V\). Writing \(Z_6=(Y-a)(Y-b)Z_4\),
these are a \(5\)-by-\(5\) Hankel equation on the
actual quartic coefficient column of \(Z_4\).
The determinant \(\Delta\) formed with \(L^\sharp\)
must vanish, including at a cofactor collapse.
The respective bidegrees of \(\nu,R_0,R_1,\Delta\)
in \((a,r)\) are \((14,7),(63,21),(57,18),(40,20)\).

## 3. Exact rational and characteristic-103 projections

Take the fixed \(r\)-resultants of \(\nu\) against
\(R_0,R_1,\Delta\). An actual common finite \(r\)
makes them zero even if a specialized leading
coefficient drops. For the rational arithmetic,
clear rational denominators and primitive contents,
then use the bidegree upper bounds to interpolate the
exact fixed determinants from integer samples. At a
sample when just the first input drops in degree, use
the other leading power with the sign
\((-1)^{n(m-i)}\), where \(m,n\) are the nominal degrees
and \(i\) is the specialized first degree; when just the
second drops use the corresponding first leading
power. If both degrees drop the nominal determinant
is zero. Two independent extra sample values for each
projection check the exact reconstruction.

The three actual resultant degrees in \(a\) are
\(637,567,455\), with exact gcd ladder degrees
\(637,91,84\). Their primitive rational gcd is exactly
\(a^{84}\). Direct calculation over \(\mathbb F_{103}\)
gives the same three degrees and monic gcd \(a^{84}\).
The only possible projected coordinate is forbidden
\(a=0\); this is an exact obstruction over both
domains and all their field extensions, not a
specialization assumption about original coefficients.

Run with Python and python-flint:

    python3 replay.py
