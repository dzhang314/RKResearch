# Moving a literal old clock makes the two-print obstruction vanish

This packet constructs **two exact real twelve-stage old banks**.
It holds the first nine actual rows and the last two clean old
clocks \(1/3,9/10\) fixed, and moves the first appended clean
clock from \(1/8\) to one of the two real roots of an exact sextic.
The two actual size-eight print columns stay independent on the
measured rows, but the old-only order-thirteen determinant
\(\Delta\) from the [fixed-bank cap](../dirk14-degree-seven-nonzero-sixth-order13-cap/README.md)
now vanishes. This is a nontrivial movement of the physical old
bank, **not** an attached scalar rule, reverse prefix, or
order-13 tableau. The [moving unscaled order-14 cap](../dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap/README.md)
still applies.

## Exact real choices and actual rows

Write \(t\) for the tenth clock \(c_{10}\). Use the actual
first-nine-plus-self rational clean row of the moving unscaled
packet for each of \(t,1/3,9/10\); the eleventh and twelfth rows
use zero coefficients at earlier appended rows. This gives all
twelve physical rows and the desired clock sums. For
\(\Delta=0\) take either simple real root in
\[
 (0.461546296175397,0.461546296175398),\qquad
 (0.868129823783331,0.868129823783333).
\]
The replay proves these two disjoint isolations with exact rational
Sturm counts and sign changes. No root collides with any other
old clock. The actual low-feature pivot, old degree-seven decoder,
and signed \(4\times4\) moment pivot are all nonzero at both
embeddings, by polynomial gcds.

## Why these are the true determinant roots

Fix the actual \(P_7+F_6\) feature equations on the nine initial
rows and the two fixed appended copies. The eleven-row
restriction has a one-dimensional nullspace. If \(K\) is its
scalar polynomial in reflected \(X\), the last decoder coordinate
for an old print is restored by enforcing its actual value at
\(1-t\), with live coefficient \(K(1-t)\). The actual measured
print values are \(A_o c^6-c^7/7\) and \(A_o(c^3h)\), not
prescribed surrogate polynomials.

Use the moment matrix \(M_{jk}=\int X^j B_t X^k\), \(1\le j\le4\),
\(0\le k\le3\), where \(B_t\) is the five-site reflected old
hull. Let \(m_{j,k}=\int X^j T_k\) for the two actual decoded
prints, \(j=1,\ldots,5\). Adding a fifth moment row and the
coefficient extractor for \(X^3\) gives the square
\[
 \begin{pmatrix}
 M & m_{1:4,0} & m_{1:4,1}\\
 (\int X^{5+k}B_t)_k & m_{5,0} & m_{5,1}\\
 (0,0,0,1) & 0&0
 \end{pmatrix}.
\]
Its Schur complement has rows \((r_0,r_1)\) and
\((\kappa_0,\kappa_1)\) in the notation of the fixed-bank cap,
so the determinant divided by \(\det M\) is exactly \(\Delta\).
The source computes the determinant with both true print
columns cleared by a common guarded denominator. After exact
cancellation the numerator has degree six and is irreducible,
and the denominator has degree seven. The original fixed value
at \(t=1/8\) is independently recovered.

The final literal row replay works in the exact common sextic
quotient, which represents both real embeddings. It checks all
200 original old rooted profiles through size eight (purity on
all five measured copies through seven and at both inherited
endpoints through eight), reconstructs both measured print
vectors from the actual rows, and checks a nonzero \(2\times2\)
minor at the moving and first fixed clean rows. No weighted
order of the twenty-stage method is inferred.

## Exact replay

The executable pins the moving clean-row source and its manifest;
the latter pins the literal original nine rows through the old
bank source.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
