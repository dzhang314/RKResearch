# A true quartic first fit with root one cannot have five contrast labels

Let \(K\) have characteristic zero or \(103\).
Let \(Q\ne0\) have degree at most four and \(Q(1)=0\).
Suppose \(Z_5\) is a monic hull of five distinct numerical
contrast labels in \(K\setminus\{0,1\}\), and \(a,b\) are
distinct members of these labels. The following system has
no solution:
\[
\begin{gathered}
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)=I_{0,b}\bigl(Y(Y-a)Q\bigr)=0,\\
 I_{0,1}\bigl(YQZ_5 Y^j\bigr)=0\qquad (0\le j\le5).
\end{gathered}
\]
Integrals are anchored formal primitives. These are three reverse
stops and six global moments, with **no** forward-stop hypothesis.
The result transfers to the original saturated positive width-25
ERK16 chart specified below. Neither the scalar result nor the
transfer here gives an unrestricted width exclusion or claims
all paid positive characteristics.

## 1. Two original end clocks and a cubic projective fit

Write \(Q=(1-Y)L\), \(\deg L\le3\), and \(r=b/a\).
For \(\widehat L(X)=L(aX)\), the coefficient vector lies in the
kernel of the following \(3\)-by-\(4\) matrix; \(0\le k\le3\)
is its column index:
\[
\begin{pmatrix}
 (k+2)^{-1}-a(k+3)^{-1}\\
 (k+3)^{-1}-a(k+4)^{-1}\\
 r^k\bigl(-(k+2)^{-1}+(1+a)r(k+3)^{-1}-ar^2(k+4)^{-1}\bigr)
\end{pmatrix}.
\]
The scalings only remove the nonzero powers of \(a,r\).
The signed column cofactors are divisible by \((r-1)^2\),
checked by exact polynomial division. This is possible
because the third primitive and its first derivative at
\(r=1\) reduce respectively to a combination of the first
two linear rows and to zero. Divide the cofactors by this
factor, which is nonzero at an actual pair. At local rank
three the resulting vector spans the fit; at lower rank
it is identically zero at the specialization.

For any candidate coefficient vector, undo normalization by
putting \(L_k=a^{3-k}\widehat L_k\). The harmless common
factor \(a^3\) keeps polynomial coefficients. Write
\(Z_5=(Y-a)(Y-b)Z_3\), with \(Z_3\) a monic cubic.
With \(\beta_s=((s+2)(s+3))^{-1}\), the six global
equations are the following Hankel matrix times the nonzero
coefficient column of \(Z_3\):
\[
 H_{i,j}=\sum_k L_k\bigl(\beta_{i+j+k+2}
               -(a+b)\beta_{i+j+k+1}+ab\beta_{i+j+k}\bigr),
        \quad 0\le i\le5,\quad 0\le j\le3.
\]
All denominators here are products of integers through sixteen.
Substituting the divided cofactors, every \(4\)-by-\(4\) minor
must vanish. If the local rank is below three this necessary
test is automatic, so it loses no degenerate fit.

## 2. Exact projections, and why reduction preserves the guards

Use the first four row subsets in lexicographic order of the
six rows. Each resulting minor has actual bidegree \((32,16)\)
both rationally and modulo \(103\). The resultant of the first
with each of the other three is used on each axis. These are
fixed-degree Sylvester determinants; a shared finite root
forces their vanishing even when a leading coefficient drops
at the other fixed coordinate.

For the exact projection, clear rational denominators and
primitive integer contents (all checked to be units at the
good prime). The upper degree bound on either integer resultant
is \(2\cdot32\cdot16=1024\). The replay interpolates its 1025
integer evaluations using Newton differences, with two extra
exact evaluations. If exactly one input degree drops at an
integer sample, multiply the ordinary resultant by the other
input's leading coefficient to the missing-degree power.
The nominal degrees are even, so the possible sign in this
rule is \(+1\). If both drop, both coefficients at the top
degree are zero and the fixed Sylvester determinant vanishes.
Thus the interpolation uses the nominal determinant, not a
degree-adaptive surrogate.

The exact primitive gcds are
\[
\begin{split}
 &a^{160}(a-1)^{32} A_6(a)^{16},\\
 &r^{144}(r-1)^{32} \bigl((4r-3)(6r-5)R_6(r)\bigr)^{16},
\end{split}
\]
where
\[
\begin{split}
 A_6(T)&=60T^6-672T^5+2828T^4-6000T^3+6935T^2-4200T+1050,\\
 R_6(T)&=9000T^6-39000T^5+71425T^4-70520T^3
                     +39376T^2-11712T+1440 .
\end{split}
\]
The resultants have degrees \(864\) and \(880\); the corresponding
gcd ladders are \((864,504,288)\) and \((880,520,304)\).
The same gcd polynomials up to units are checked directly
in the modular projection. There is no assumption here that
a modular factor or multiplicity lifts from the good prime.

An actual pair has \(a,r\notin\{0,1\}\) and \(ar\ne1\), so it is
a root of the two remaining axis polynomials. In characteristic
zero take an algebraic solution of the scalar polynomial system
if one exists, by the weak Nullstellensatz (encode the nonzero
guards by inverses and choose affine charts for the two projective
vectors). This need not specialize any original tableau.
At a place over \(103\) both \(a,r\) are integral since the
two remaining axis polynomials have unit leading coefficients.
Their reductions belong to the six and eight geometric root
lists of Section 3. Independently normalize each projective
vector \(\widehat L,Z_3\) to be integral with some unit coordinate.
The local equations and \(H(\widehat L)Z_3=0\) are homogeneous
in the two vectors and use good denominators, so they survive
reduction. This allows arbitrary loss of leading degree in
either vector. All reduced axis pairs still avoid \(a=0,1\),
\(r=0,1\), and \(ar=1\), as verified on the full geometric
list, not inferred from the original inequalities.

## 3. All geometric fibres in characteristic 103

The six roots of \(A_6\) and the eight roots of
\((4r-3)(6r-5)R_6(r)\) are simple and split in
\(\mathbb F_{103^4}\). The replay examines all 48 pairs.
At 42 the local kernel is a line; the original Hankel
matrix has full column rank there. At the other six the
local kernel is a plane. It tests the affine chart
\(s_0+T s_1\) for an exact basis, where the fifteen maximal
minors have univariate gcd one; and the point at infinity
\(s_1\), where a maximal minor is nonzero. Thus no pair
has a nonzero projective hull column even over an
algebraic extension. This both excludes the direct
characteristic-\(103\) case and contradicts the proposed
characteristic-zero reduction.

Run the exact and finite replay with Python and python-flint:

    python3 replay.py

For the directly modular assertion alone, run:

    python3 replay.py --mod-only

## 4. The saturated positive original chart, regardless of partner

For an original strict explicit width-25 order-sixteen tableau,
suppose \(f_6=6,\ f_7\in\{7,8\},\ f_8=10\), there are exactly
seven numerical seed labels of \(d=2A^{\mathsf T}(yb)-y^2b\),
the fifth fit has positive rank, and the physical seed and
compensated nonorigin blind ranks satisfy \(m+h=19\).
The [lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
earns the true quartic/tertiary pair \((Q,P)\), full original
\(E_8\) annihilator, and at least five numerical contrast labels
of \(V=ybQ(y)-dP(y)\). Saturation makes these exactly five
distinct original physical contrasts, and the physical
origin is seed or contrast.

If the origin is in contrast, the
[direct 103 reverse-only proof](../erk16-width25-five-contrast-reverse-only-103/README.md)
and its [characteristic-zero transfer](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
already exclude its original scalar system.
If the origin is seed, \(Q(1)=0\) by the true pure origin value;
there is no numerical one in contrast. The original two
unmasked latest reverse tests and the previous masked one
are the stops of Section 1, using the
[full-\(E_8\) physical identity](../erk16-paid-physical-weak-ingress/README.md),
Section 3. The original multipliers \(Z_5Y^j\), \(0\le j\le5\),
have degrees at most ten and kill all physical \(V\) entries;
they give the six global tests. The original \(P\)-degree
bound three and \(Q\)-degree bound four earn these identities.
The division \(Q=(1-Y)L\) is only a scalar change afterwards:
it does **not** claim any divided lift, and does not introduce
support at any repeated seed clock \(1\). This closes also
the saturated zero-partner case in characteristic zero and
\(103\), without changing the separate
[all-paid nonzero-partner result](../erk16-width25-seven-seeds-saturated-nonzero-partner/README.md).
Nonsaturated seven-label cases and an unconditional
stage lower bound are not addressed.
