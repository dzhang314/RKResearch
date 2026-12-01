# Exact closure of the movable fourth truthful-site ERK12 splice

The real distinct live \(F_8/R_6/S_8\) splice with the genuine
[movable old plane](../erk12-twenty-f8-movable-old-ingress/README.md)
cannot have ordinary order twelve when the nonendpoint truthful
old \(r\) is the **fourth** reverse nonendpoint receiver.
The chronological last three in primal clocks are \(q,p,s\),
so \(q=1-r\); the first reverse nonendpoint \(\ell\) has
primal clock \(x=1-\ell\). The six scalar nonendpoint
labels, their original nonzero signed masses, their \(G_5\)
values, and the literal endpoint folds remain those of the
original chart. Exterior clocks are included. Repeated or
dead scalar labels and the other old-site placements are
not claimed here; this does not change an unrestricted
stage bound.

The [actual fourth-spike reduction](../erk12-twenty-f8-movable-old-r-fourth-spike/README.md)
gave two necessary characteristic-zero equations in the
actual last pair \((p,s)\): the genuine real contact
\(C_2(p,s)=0\) of bidegree \((36,48)\), and the live factor
\(L_4(p,s)=0\) of bidegree \((168,168)\) of its exact physical
two-quotient norm. All other norm factors divide original
nonzero discriminant, endpoint or collision guards. That
reduction also excludes the pure determinant boundary.
No old site moved in obtaining those two equations.

## Exact signed projective elimination

The univariate eliminant in \(s\) is the **fixed-degree**
Sylvester determinant \(\operatorname{Res}_p(L_4,C_2)\).
Any actual common finite \(p\) makes this determinant zero,
even if a leading coefficient specializes to zero. Each
determinant term uses 36 coefficients of \(L_4\) and 168
of \(C_2\), so its degree in \(s\) is at most
\(36\cdot168+168\cdot48=14112\). This bound is for the
characteristic-zero determinant, not a numerical degree
guess after reduction.

The replay evaluates the exact integer resultant at every
integer from \(-7056\) through \(7057\) **except \(0\)**.
The skipped sample is exactly where at least one input's
leading \(p\)-coefficient is zero. Every included sample is
checked to retain both input degrees; there the native
univariate resultant is the value of the fixed-degree
Sylvester determinant. There are 14113 valid samples,
enough for the degree bound. No value or limiting sign
is imputed at the missing sample.

For clarity, if the full interval begins at \(a=-7056\)
and has \(N+1=14114\) entries, the inverse Lagrange
denominator for a retained point \(x=a+i\) is
\[
 \frac{(-1)^{N-i}\binom Ni}{N!}
       \prod_{h\in\{\text{omitted integer samples}\}}(x-h).
\]
The missing linear factor thus multiplies the numerator,
rather than changing a sign or acting like a zero datum.
The numerator sums are reconstructed by divide-and-conquer
products of the retained linear factors. Exact division
by \(N!\) and two external exact samples at \(-7057,7058\)
are independently checked. The signed determinant has
degree 13932.

After primitive integer normalization its exact factor
product, up to one nonzero rational constant, is
\[
 s^{432}\,[132G(s)]^{1080}\,
 Q_5(s)^{108}\,J_{7560}(s),\qquad
 Q_5(s)=792s^5-1650s^4+1200s^3-360s^2+40s-1 .
\]
The replay checks this product by exact polynomial
division and multiplication. Only \(s=0\) and \(G(s)=0\)
are dropped at this step, by true scalar liveness.
The two eligible factors are proved irreducible by
intersecting residue factor degree subset sums, with
unit leading coefficients in the reductions. For the
degree-7560 factor the primes are
\(13,17,19,23,29,31,37\).
No factor is discarded merely because it has a large
degree or seems to have no real roots.

## Both eligible labels close

For \(Q_5\), specialize the two actual \(p\)-polynomials
in its characteristic-zero number field first.
They have exact \((p-s)^{12}\) and \((p-s)^9\) factors,
respectively, removed by the original \(p\ne s\).
The remaining specialized degrees are 156 and 27.
At its simple place \((13,s=12)\), a unit leading
coefficient in one actual polynomial makes the true
\(p\) integral, and the residue gcd is 1.
Thus its entire legitimate complementary fibre is empty.

At the simple place \((19,s=16)\) of \(J_{7560}\),
both \(p\)-degrees retain their actual values. The true
\(p\) is integral, and the common residue factor is
\(p-3\). The actual primal Jacobi nodal polynomial is
monic with six distinct live nonendpoint roots and the
true two-node denominator is a unit. The four unused
roots split as \(4,7,13,17\).
Therefore every algebraic choice of the true fourth
\(q\) and the distinct primal first \(x=1-\ell\) reduces
to an ordered pair of those four roots.

Now test the original rows, not just the two resultants.
With the original pure determinant \(A(y)\) on
\(X(X-1)(X-p)(X-s)\langle1,X\rangle\) from the
[fourth-spike proof](../erk12-twenty-f8-movable-old-r-fourth-spike/README.md),
write \(Z_\ell=30I_\ell S_r\). Clearing the actual
q-spike \(kA(q)+A(1)\) without dividing a residue
guard gives
\[
 A(q)N(1)[-G(q)Z_\ell+G(x)r^5]
     +A(1)qrG(q)N'(q)Z_\ell=0 .
\]
The replay tests all distinct \(q,x\); only
\((q,x,r,\ell)=(17,7,3,13)\) satisfies this true high
equation in the residue field.
The actual second reverse \(t\) is the reflection of one
of the other two unused primal roots, regardless of the
orientation of the remaining early receiver.
At its two choices \(t=7,16\), the genuine
\[
 G(\ell)[I_tS_r-S_r(t)(t-\ell)]-G(t)I_\ell S_r
\]
has respective residues \(14,10\), both nonzero
modulo 19.

Each simple label root supplies a \(p\)-adic field embedding
and extensions to the other algebraic clocks. Degree
retention makes the required penultimate \(p\) integral,
and the remaining label variables are roots of the
actual monic nodal. Every real algebraic choice therefore
reduces to one of the enumerated assignments at that
place. All displayed necessary equations are preserved
under this specialization. This is why failure of the
actual original first-two and late conditions excludes all
characteristic-zero choices above \(J_{7560}\), not merely
the particular finite-field point.

## Replay

With Python, SymPy and python-flint:

    SYMPY_GROUND_TYPES=flint python3 -B verify.py
    sha256sum -c MANIFEST.sha256

The replay regenerates the two physical last-pair equations
from the sibling fourth-spike packet, then all interpolation,
exact factor divisions, irreducibility profiles and original
residue tests. Pass --workers 0 for a serial replay.
The four-worker integer interpolation took about 15 minutes
on the development computer before final factor/guard checks.
The source writes no large coefficient file.
