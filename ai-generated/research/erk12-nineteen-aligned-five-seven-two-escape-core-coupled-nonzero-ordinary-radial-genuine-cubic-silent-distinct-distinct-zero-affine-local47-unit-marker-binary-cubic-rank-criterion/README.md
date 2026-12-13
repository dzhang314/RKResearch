# A binary-cubic rank criterion for unit inverse lines

**Lemma.** Over any field, in a separable monic quintic quotient, the existence of an invertible geometric pencil line (over an algebraic closure of the coefficient field) with an inverse of degree at most two is equivalent to a single rank rise in a \(6\times7\) matrix. This handles all projective lines, repeated evaluation factors, and singular pencil lines without a per-coordinate root scan. In the ERK12 application the [original primitive plane](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-primitive-inverse-plane/README.md) and its distinct chart guards must already be earned. No canonical family-wide exclusion or numerical test is asserted. Unrestricted real ERK12 remains **19–20**.

## 1. Two cubics and their denominator quintic

Let the five distinct roots of the separable quintic be \(z_1,\ldots,z_5\) in a splitting field. For pencil basis elements \(V_0,V_1\) of degree below five, write \(l_i=\lambda V_0(z_i)+\mu V_1(z_i)\) and \(\delta=\prod_i l_i\). A projective line \([\lambda:\mu]\) is invertible exactly when \(\delta\ne0\). Take \(I_m=\{1,2,3,m\}\) for \(m=4,5\) and form the homogeneous binary cubics
\[
 C_m=\sum_{i\in I_m} w_{i,m}\!\prod_{j\in I_m\setminus\{i\}} l_j,\qquad
 w_{i,m}=\frac1{\prod_{j\in I_m\setminus\{i\}}(z_i-z_j)} .
\]
At an invertible line, \(C_m/\prod_{i\in I_m}l_i\) is the third divided difference of the inverse values on \(I_m\). The first three distinct interpolation slots determine a unique quadratic, and the two cubics check its remaining two values. Thus the desired lines are the geometric common zeros of the cubics at which \(\delta\ne0\).

Let \(S\) consist of the six columns of coefficients in degree five of \(\lambda^2 C_m,\lambda\mu C_m,\mu^2 C_m\) for \(m=4,5\). Let \(v_\delta\) be the column of coefficients of \(\delta\). The exact criterion for the existence of a desired geometric line is
\[
                      \operatorname{rank}[S\mid v_\delta]>\operatorname{rank}S .
\]
Here and below rank is unchanged by extending the coefficient field to check geometric points.

## 2. Why membership in degree five is enough, including poles

If some \(l_i\) is identically zero, then \(\delta=0\), no line is invertible, and rank does not rise. Otherwise \(\delta\ne0\). If both cubics are identically zero, any line away from the finitely many poles over the algebraic closure would work and the rank rises. This case is also impossible for a genuine two-plane by the independent inverse-plane lemma, but it need not be removed to prove the criterion.

When at least one cubic is nonzero, let \(G=\gcd(C_4,C_5)\) be homogeneous. If exactly one is identically zero, take the other as \(G\); if the two are proportional and nonzero, take either. The zero locus of \(G\) consists precisely of their common projective zeros. We show that **at every pole** the multiplicity in \(G\) is at most that in \(\delta\).

Work over the algebraic closure. At a pole \(p\), let \(s\) be the number of vanishing \(l_i\); they are nonzero forms, proportional to the same linear factor, so the multiplicity of \(\delta\) is \(s\). If a set \(I_m\) sees just one such slot, the corresponding cubic has exactly one nonzero summand there. Thus \(s=1\) is not a common zero, and \(s=2\) is not a common zero unless both slots \(i,j\) lie in the shared triple. An \(s\ge3\) pole already has multiplicity at least the degree of \(G\).

In the remaining case, write \(l_i=aL,\ l_j=bL\) for nonzero scalars \(a,b\) and the linear form \(L\) vanishing at \(p\). If \(k\) is the third shared slot, division by \(L\) in either cubic gives at \(p\) a unit product times \(b w_{i,m}+a w_{j,m}\): only the terms omitting \(i\) or \(j\) survive. The weight ratio is
\[
 \frac{w_{i,m}}{w_{j,m}}
   =-\frac{z_j-z_k}{z_i-z_k}\frac{z_j-z_m}{z_i-z_m}.
\]
It differs for \(m=4,5\), since the cross difference of the two last ratios has nonzero numerator \((z_j-z_i)(z_4-z_5)\). Therefore the two first coefficients cannot both vanish: at least one cubic has multiplicity exactly one. This argument is valid also in characteristic two; it never divides by two. It proves the needed multiplicity bound irrespective of identical or proportional cubics.

Consequently there is **no** invertible common projective zero exactly when \(G\mid\delta\). To turn divisibility into membership in the column span, write \(m=\deg G\) and divide the cubics by \(G\). If \(m=3\) one quotient is a nonzero constant, so the equivalence of membership and divisibility is immediate. Otherwise the two coprime quotients have degree \(d=3-m\ge1\). In binary degree \(n\ge 2d-1\), their ideal is the full homogeneous degree-\(n\) space: the map from two degree-\((n-d)\) spaces has kernel consisting of multiples of the single coprime relation of degree \(2d\). Its rank is \(2(n-d+1)-\max(0,n-2d+1)=n+1\). Apply to \(n=5-m\ge2d-1\). Thus \(G\mid\delta\) implies \(\delta=U C_4+V C_5\) with \(U,V\) homogeneous quadratics, and the converse is immediate. This proves the rank criterion including the projective point at infinity.

## 3. Descent and bidegrees for the actual \(47\)-chart

For the fixed \(D_5\), in the coordinate \(Y=2Z-1\) direct binomial expansion gives \(8D_5((1+Y)/2)=Y(33Y^4-30Y^2+5)\). Modulo \(47\) its quartic is \(33(Y^2+18Y+12)(Y^2-18Y+12)\): their product is \(Y^4-300Y^2+144\) before the factor \(33\). Both discriminants are \(41=-6\bmod47\), a nonsquare since \(6^4,6^8,6^{16}\) reduce to \(27,24,12\) and \(6^{23}\equiv1\), hence \(41^{23}\equiv-1\). The two irreducible quadratics are distinct and miss the midpoint \(Y=0\). This checks separability and the concrete \(1,2,2\) pattern.

Choose the shared triple as the midpoint and one conjugate pair. Frobenius on the constant splitting field \(\mathbb F_{47^2}\), fixing the original polynomial indeterminates, swaps \(C_4,C_5\). Their sum and their difference divided by any nonzero trace-zero \(\theta\in\mathbb F_{47^2}\) are defined over \(\mathbb F_{47}\) and replace the two cubics by an invertible column transformation. The product \(\delta\) is already defined over \(\mathbb F_{47}\). This does not say anything about the parity of the full residue field of an actual point.

On the three-unit pivot chart of the [canonical coefficient triples](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/README.md), use the three exact equations for \(A,B_1,B_2\) in the \(B_3,B_4\) basis. Their [pinned exact degrees](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-plane-reverse-selector/receipt.txt), together with the [first triple](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/receipt.txt), are \((11,2)\) each, a polynomial degree check rather than a remainder fit at the fixed site. Clear the plane by the product of the three pivots, which is a unit precisely on this chart. The resulting pencil entries have bidegree at most \((33,6)\), the descended cubic columns \((99,18)\), and the quintic column \((165,30)\). Rank strata of this single base-field matrix are constructible polynomial tests. Augmented minors using the quintic have bidegree at most \((660,120)\). This supplies a family-wide criterion for **unit inverse lines on that pivot chart**, not an evaluation of those strata on canonical \(F,M\). The determinant of \(S\) alone can vanish at pole-only support. The fixed degree-thirteen outcome therefore does not by itself establish nonvanishing of a projected family resultant; off-pivot and singular marker alternatives remain distinct.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
