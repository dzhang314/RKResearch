# Exact resultant degree for a paid-pivot zero-affine projection

**Theorem.** In the regular real nineteen-stage distinct/distinct genuinely coupled radial harmonic-cubic \(r\ne2\) chart, consider the identically-zero affine branch and the additional paid selections in §1. The four exact first-eight rank minors constructed below have \(t\)-resultants with \(F(t,r)\) of degree **21,357**. For the first two resultants the leading coefficients are units at both 47 and 101, so the true scale of a tableau in this paid subchart is integral at any place over either prime. At 47 its residue must be a root of the computed common resultant residue factor. No assumption of unit pivots at such a place is needed for the \(t\)-integrality claim itself; the denominators in §1 are required to be nonzero in characteristic zero. This does not exhaust their vanishing branches, prove integrality of \(r\) at every such place, or exclude the regular \(F\) intersection. The unrestricted real ERK12 interval remains **19–20**. Written characteristic-zero degree proof with exact arithmetic replay, not native Lean.

## 1. Construct the integer polynomial tests only on the paid subchart

Take the original [zero-affine rank matrix](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-prefix-gate/README.md), whose columns are the nonconstant coefficients of \(L,XL,X^2L\) modulo the fixed quintic. In [original symmetric prefix coordinates](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md) use the genuine lower four-row stage-eleven Cramer numerator \(H\), with only the first eight physical middle stages \(3,\dots,10\) as donors.

Here the paid subchart requires the old symmetric construction do all of the following in characteristic zero:
* Use \(t\ne0,\ r\notin\{0,2\}\), \(D_5(2t)\ne0\), the true cubic harmonic leader, the two distinct and disjoint harmonic and earlier late quadratics \(Q,\mathcal T\) with their regular old-label separations, and the nonzero coefficient \(l\) in the late-product recovery. Keep the old inverse tests for \((X-1)(X-2)\) and \(f\) modulo \(Q\), and for the true late head denominator and \(K_0+K_1 V_{\mathcal T}\) modulo \(\mathcal T\). In particular each quotient inversion used to build the compensated first-eight rows must exist, and the original five-column old calibration frame must have full rank. A singular presentation of any of these rows is not covered here.
* Use the full-degree quadratic \(B_{10}\) and the affine remainder of the original divided square, \(j_0+j_1 X_{10}\), with \(j_1\ne0\). This recovers the real tenth clock as \(-j_0/j_1\). Here also use \(D_g(X_{10})\ne0\) for the genuine tenth head \(V_{10}=H_g(X_{10})/D_g(X_{10})\). If this particular pivot fails, the present determinant with its last-column scaling is not a paid test; the other pivot is not substituted implicitly.
* Keep all rational denominators used in these original formulas nonzero. In the symbolic fraction clearing, take \(d\) to be the least common denominator of the twelve coordinate pairs in the monic quadratic \(B_{10}\) quotient, computed by the replay; require its specialization nonzero. Clear \(j_0,j_1\) over a common denominator, with numerators \(J_0,J_1\); require that common denominator and \(J_1\) nonzero at the true point. These are characteristic-zero guard conditions, not an assertion that their reductions at 47 or 101 are nonzero.

For the exact generic computation, reduce the formal tenth coordinate by the monic quadratic \(B_{10}\) before recovering its value. In the Cramer determinant multiply the last donor column by \(D_g(X_{10})\); its entries then use \(H_g(X_{10})\) polynomially. This changes the true \(H\) by just a nonzero scalar on the paid subchart. Substituting the normalized variable \(Z=tX\) in the fixed \(D_5\) quotient, let
\[
 L\coloneqq H(Z/t)(Z-2t)\big((Z-1)\phi(Z)\big)^{-1}
                        \pmod{D_5(Z)} .
\]
The fixed inverse is the exact one of the zero-affine theorem. Thus the twelve entries are rational pairs \((a+bX_{10})/d\). Substitute the actual affine recovery and make the entries polynomial by the common scalar \(dJ_1\). This yields the \(4\times3\) polynomial matrix for which the replay computes the scalar entry gcd of bidegree \((109,36)\). On a true zero-affine solution that scalar does not vanish: before removing it the matrix is a nonzero scalar times the genuine first-eight matrix. Multiplication by \(L\) in the five-dimensional quintic quotient is invertible for a true zero-affine solution, since \(H\) is coprime to \(P\), \(D_5(2t)\ne0\) and the fixed inverse is a unit. Projection onto nonconstant coefficients can lose at most one of the three independent input directions \(1,Z,Z^2\), so that matrix has rank at least two and is not zero. Thus no genuine point of the paid subchart is discarded by dividing the common scalar factor.

Take the four maximal minors after this scalar division, and denote their primitive integer representatives by \(G_0,\ldots,G_3\), ordered by increasing row-index triples. The replay constructs them over \(\mathbb Q[t,r]\) rather than lifting unverified modular polynomials. Each has bidegree \((393,99)\), and their common bivariate gcd is one. A true zero-affine point of the paid subchart satisfies \(F(t,r)=G_i(t,r)=0\) for every \(i\); taking the primitive integer representative of \(F\) changes none of these statements. Define
\[
                       R_i(t)\coloneqq \operatorname{Res}_r(F,G_i).
\]

## 2. Prove the exact degree by two local contacts at infinity

In the convention with horizontal coordinate the exponent of \(r\) and vertical coordinate the highest \(t\)-exponent in that coefficient, the replay verifies the following upper Newton polygons:
\[
 \begin{aligned}
 F &: (0,60),(16,100),(31,125),(32,126),(36,126),\\
 G_i &: (0,210),(42,315),(87,390),(90,393),(99,393).
 \end{aligned}
\]
The slopes give the growth exponents \(-5/2,-5/3,-1,0\) of the \(r\)-roots of \(F\) at infinity, with multiplicities \(16,15,1,4\). On those four valuations, substitution in \(G_i\) gives possible leading exponents \(210,245,303,393\), respectively. Together with the \(r^{36}\) leader of \(F\) this gives the initial Sylvester degree bound
\[
             126\cdot99+16\cdot210+15\cdot245+303+4\cdot393
                                  =21,384.
\]
This is equally the degree obtained from the product of \(G_i\) over the \(r\)-roots when no edge leading evaluation cancels.

The edge polynomials of \(F,G_i\) have constant gcd at the two fractional valuations, so there is no leading cancellation there. At exponent \(0\) there is exactly one common edge root \(212/61\), simple in the edge polynomial of \(F\). At exponent \(-1\) the only common leading ratio is \(-129/1060\), again simple for \(F\). No simplicity of the \(G_i\) edge root is used. To determine the losses, put \(s=1/t\), replace \(r\) by \(t^\alpha u(s)\) at the two integral exponents \(\alpha\), and scale off the corresponding leading powers of \(t\). The simple initial \(F\)-root has a unique formal lift: determine each next coefficient so the next scaled \(F\) coefficient vanishes, dividing by the nonzero leading derivative. The replay forms these jets over \(\mathbb Q\) and substitutes them into each exact scaled \(G_i\). The first nonzero coefficients occur at orders 18 and 9, respectively. Thus all four products lose exactly \(18+9\), giving \(\deg_t R_i=21,357\) over \(\mathbb Q\). No leading degree is inferred by identifying a lowered modular degree with the exact degree.

## 3. What survives reduction

The first two primitive integer resultant calculations reduce at 47 and 101 with the same input \(r\)-degrees \(36,99\); their specialized \(t\)-degrees are exactly \(21,357\). Because the integer resultant is a Sylvester determinant of those fixed \(r\)-degrees, these are reductions of the actual polynomials \(R_0,R_1\). The exact degree from §2 thus proves that their top **\(t\)-coefficients** are units at both primes, not merely that some coefficient survives. Every actual \(t\) in the paid subchart is a root of both resultants, so monic normalization at either place makes it integral there.

One bounded gcd calculation modulo 47 has degree \(20,595\), with squarefree support degree \(1,686\). These are residue degrees, not a characteristic-zero candidate enumeration. The gcd with the polynomial \(r^{36}\)-coefficient of the reduced \(F\) has degree three. Thus at any common-\(t\) residue outside the roots of this latter gcd, the **evaluated \(r\)-leader of \(F\)** is also a unit and the genuine \(r\) is integral. At the exceptional residues where the evaluated leader vanishes, this argument says nothing about \(r\)-integrality. None of these degree statements assert that the original old-sheet denominators are units at a particular residue or that a residue root lifts.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
