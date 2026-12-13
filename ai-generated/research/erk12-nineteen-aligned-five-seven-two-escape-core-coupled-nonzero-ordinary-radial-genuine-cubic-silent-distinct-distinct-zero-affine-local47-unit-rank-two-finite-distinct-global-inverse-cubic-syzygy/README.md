# Three inverse cubics and a universal double-pivot factor

**Proposition.** On the shared paid real regular width-nineteen zero-affine finite-distinct unit-marker rank-two chart at \(47\), keep \(B_4\ne0\) and the separate residue pivot \(\Delta\ne0\). The two inverse pencil equations admit a third genuine cubic syzygy with the same coefficient cap. In addition their raw padded \(b\)-resultant has an exact universal factor \(\Delta^2\). These are strict symbolic \(r\)-projection refinements on the Delta-unit chart; they do not compute the global projection, eliminate an actual tableau, or change unrestricted real ERK12 (**19–20**). The genuine \(\Delta=0\) stratum is discussed only through separate polynomial identities below.

## 1. A third exact cubic, not a divided guard

Use the [inverse-pencil variables](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-inverse-pencil-selector/README.md) \(b=B_3/B_4\),
\[
 L=Z^4+bZ^3+pZ^2+jZ+k,\qquad
 a=b-D_4,\quad C=D_3+D_4a-p,
\]
and \(\alpha=a^2+C,\ \beta=-j+pa+D_2,\ \gamma=-k+ja+D_1\). On the paid pivot, \((k-D_1,j,p)= (b\,\boldsymbol U+\boldsymbol V)/\Delta\), affine in \(b\). With
\[
 \psi=p\alpha-b\beta-\gamma,\qquad
 \chi=jC-D_0-aD_1-D_4\gamma,
\]
the first two conditions are \(F_2=\beta^2+\alpha\psi\) and \(F_1=\gamma\beta+\alpha\chi\). The following polynomial identity is exact:
\[
 \beta F_1-\gamma F_2=\alpha J_3,\qquad
 J_3=\gamma^2+\alpha(pk-j^2+D_2j-D_1p)-\beta(D_0+a k).
\]
Indeed the left side is \(\alpha(\beta\chi-\gamma\psi)\); replace \((b-D_4)\gamma+jC\) by \(j\alpha-a k+aD_1\), and \(j\beta-p\gamma\) by \(pk-j^2+D_2j-D_1p\). This proves the formula in the polynomial ring, with signs as written. At an actual monic inverse line \(\alpha\) is nonzero by the parent exact root argument, so \(J_3=0\) is necessary. At a spurious point with \(\alpha=\beta=0\), \(J_3=\gamma^2\); this can kill false two-cubic intersections, although \(\alpha=\beta=\gamma=0\) still requires excluding the forbidden \(\alpha=0\) rather than calling it physical.

All three \(b\)-degrees are at most three. Write \(p_1,j_1,k_1\) for their affine low-read linear coefficients. The top \(b^4\) coefficient cancels for \(F_2\) as \(p_1^2-p_1^2\), for \(F_1\) as \(j_1p_1-D_4j_1+j_1(D_4-p_1)\), and for \(J_3\) as \(j_1^2+p_1k_1-j_1^2-p_1k_1\). No coefficient equality in just one scale is assumed.

For integer-degree bounds in the residue polynomial ring, use the [cleared low read numerators](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-unit-inverse-cubic-pilot/README.md#1-two-exact-cubics-no-pivot-division-before-projection)
\(P_0=\Delta(k-D_1),\ J_1=\Delta j,\ P_2=\Delta p,\ K_N=P_0+D_1\Delta\).
Let
\[
 C_N=(D_3+D_4a)\Delta-P_2,\quad
 A=\Delta a^2+C_N,\quad B=-J_1+P_2a+D_2\Delta,\quad
 \Gamma=-P_0+J_1a .
\]
Then the third cleared cubic is
\[
 \widehat J_3=\Delta\Gamma^2+
 A\{P_2 K_N-J_1^2+\Delta(D_2J_1-D_1P_2)\}
        -\Delta B(\Delta D_0+a K_N).
\]
Thus \(B\widehat F_1-\Gamma\widehat F_2=A\widehat J_3\) exactly. All three cleared equations have coefficients of bidegree at most \((33,6)\) in \((T,r)\), from triples of bidegree \((11,2)\). This factor count takes place before any evaluation or pivot guard. On the paid pivot these are \(\Delta^3F_1,\Delta^3F_2,\Delta^3J_3\), respectively.

## 2. Exact universal Delta squared factor, with no guessed primitivity

Independently of the specialization of the reads, let \(\delta\) be an indeterminate in the two explicit formulas for \(\widehat F_1,\widehat F_2\) in place of \(\Delta\). Take the six coefficients of the three affine numerators \(P_0,J_1,P_2\) as independent indeterminates. At \(\delta=0\), the two cleared cubics are
\[
                    \widehat F_1=J_1P_2^2,\qquad
                    \widehat F_2=P_2^3 .
\]
Pad both to degree three in homogeneous coordinates for the fixed \(6\) by \(6\) Sylvester determinant. At \(\delta=0\) its six shifted coefficient rows are degree-five binary forms all divisible by the same degree-two binary form \(P_2^2\). Their span over the fraction field of the independent coefficients has dimension at most four; this also handles a lower affine \(b\)-degree because the profile is homogeneous. If \(P_2=0\), the specialized rows are all zero.

Make a constant invertible row transformation over that fraction field so that at least two rows vanish modulo \(\delta\). The determinant is then divisible by \(\delta^2\) over that field; since the coefficients in \(\delta\) were polynomials in the independent parameters, its first two coefficients are identically zero as polynomials. Substituting the literal canonical triples therefore proves
\[
        \Delta^2\mid\operatorname{Syl}^{(3,3)}_b(\widehat F_1,\widehat F_2)
                       \quad\text{in }\mathbb F_{47}[T,r].
\]
There is no premise that \(\Delta\) is irreducible or squarefree, and no resultants are rebuilt. The raw degree bound is \((198,36)\); if nonzero, the exact factor quotient has bound \((176,32)\), since the actual common \(\Delta\) has bidegree \((11,2)\). Removing this power is safe on the **whole** stated \(\Delta\ne0\) stratum. It is not safe justification for excluding a root where the evaluated pivot vanishes. A resultant identically zero still gives no finite \(r\) support from this test.

At any fixed affine residue point where a chosen cubic base has genuine nonzero leading coefficient and positive actual degree \(n\le3\), a simultaneous projection is also possible. For example use \(\widehat F_2\) as the base and the four fixed products with second polynomial \(\widehat F_1+c\widehat J_3\) for \(c=0,1,2,3\). Over the splitting field of the base polynomial, the product in \(c\) has degree at most \(n\) and is identically zero exactly when a **same finite root** annihilates both other polynomials. Four distinct coefficient samples test that identity, multiplicities allowed. This statement assumes the actual base degree has been paid; at degree drops or when a base polynomial is identically zero, keep corresponding branches or reroute to a nonconstant base after verification. Projected \(r\) roots can be false positives, and no arbitrary leading or apparent-pivot factor is removed. This is a design note rather than a driver or a resource approval.

## 3. What can be recovered on a separate Delta drop

The [canonical normalization proves full residue polynomial identities](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-zero-pivot-guard-removed/README.md#1-the-three-actual-global-residue-polynomials-are-associates), not merely equations on an unknown real solution set. Thus
\[
 \Delta(U_i m_j-U_j m_i)=(U_i V_j-U_j V_i)B_4
\]
holds identically, without dividing by a pivot. At a **fixed scale field** if \(\Delta(T,r)\) is nonzero as a polynomial in \(r\), and if divisibility of the literal right scalar minor by that polynomial is independently checked there, then its exact polynomial quotient is a genuine lower-read constraint even at roots of \(\Delta(T,\cdot)\), by cancellation before specializing \(r\). This is the safe mechanism for extending a fixed high-read test to a lower plane relation. Raw Cramer Plücker identities before primitive divisions do not alone verify this divisibility for the normalized full polynomials. No global drop-set elimination or universal full-plane divisibility is asserted here.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
