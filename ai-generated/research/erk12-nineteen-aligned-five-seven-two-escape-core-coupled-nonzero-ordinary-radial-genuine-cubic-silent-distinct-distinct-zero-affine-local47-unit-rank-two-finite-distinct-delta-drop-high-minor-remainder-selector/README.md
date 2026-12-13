# Three fraction-free high minors at the global Delta-drop pivot

**Scope.** In the shared paid regular real width-nineteen zero-affine finite-distinct real chart at \(47\), keep the unit primitive marker, canonical nonzero residue rank two and \(B_4\ne0\). On the separate residue \(\Delta=0\) part the original high equations force the three scalar minors \(E_{ij}=U_iV_j-U_jV_i=0\). This held selector tests their exact divisibility from the seven recorded small polynomials, and computes **at most one** small necessary scale resultant only if a checked remainder is nonzero. No finite/rank candidate is treated as physical, no \(F,M\) are reconstructed, and there is no unrestricted real ERK12 change (**19–20**).

## 1. A checked dichotomy, with the exact degree bounds

The [Hasse compensation proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-delta-drop-hasse-compensated-plane/README.md) gives the full polynomial identity \(\Delta(U_i m_j-U_j m_i)=E_{ij}B_4\) for the same canonical low/high reads, before feasible-point evaluation. On the actual drop, \(bU+V=0,\ b=B_3/B_4\); thus all the stated minors are necessary. The input is their literal signed normalized TRIPLES record, not derived by assuming primitive normalization preserves an untested Plücker factor.

Let \(d_2=[r^2]\Delta\). The actual \(\Delta\) has bidegree \((11,2)\). At the algebraic specialization \(T=2\) it is exactly \(19+30r+12r^2\), with discriminant \(35\) nonsquare modulo \(47\). Thus the global discriminant is not a square in \(\mathbb F_{47}(T)\): if its polynomial were such a square, the reduced rational square root would have constant denominator, so every nonzero specialized value would be a square. Hence \(\Delta\) is irreducible of degree two over that function field, irrespective of any Cartesian polynomial content in \(T\). This use of \(T=2\) is not a claim that it is physically admissible.

For each \(E\) of bidegree at most \((22,4)\), perform exactly three fraction-free \(r\) reduction steps from slots \(4,3,2\), keeping the explicit identity
\[
                   d_2^3 E=\Delta Q+R,\qquad \deg_r R<2 .
\]
Both sides have \(T\)-degree at most \(55\). No polynomial leading coefficient is inverted at any evaluated point. If \(R=0\), the generic divisibility is decided. To distinguish **full polynomial** divisibility from a quotient only over \(\mathbb F_{47}(T)\), separately try exact coefficientwise division of \(Q\) by \(d_2^3\), and check the literal multiply-back. The exact full-plane quotient, when it exists, has bidegree at most \((11,2)\) and directly gives the compensated low-plane read even at \(\Delta=0\). A generic quotient alone does not give that conclusion at a \(d_2\)-drop. If all three \(R\) vanish, stop with that structural result; it is not a scale cut, and no resultant follows.

If some \(R\ne0\), take only the corresponding \(E\) with smallest \(r\)-degree (then \(T\)-degree and lexicographic pair order). Irreducibility of \(\Delta\) over the function field and the nonzero remainder prove its resultant nonzero there. For \(m=\deg_r E\le4\) use the fixed \((2,m)\) Sylvester determinant, at most size six, of degree at most \(11m+2\deg_T E\le88\) in \(T\). A true common finite \(r\) annihilates its shifted rows by the ascending power vector, even when some specialized degree drops. If \(m=0\) this determinant is simply \(E^2\); its zeros are still necessary. No other resultant or broad proof reconstruction is required.

## 2. Exact known scale divisors from actual kernel multiplicities

The program independently checks the following multiplicities on the **chosen** \(E\), before exact division by the resulting scalar in \(T\).

* At the [verified old \(q_0\) base](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-locus/OBSERVED.md), every scalar constant \(r\)-coefficient vanishes, giving the true common root \(r=0\) and at least one null power vector. It also checks the literal \(d_2\) is a unit in that quartic algebra and \(r=22262108\) (ascending byte representation) is a distinct nonzero second root of \(\Delta\) everywhere on \(q_0\). If the chosen \(E\) also vanishes on that second root, the two true power vectors are independent, proving order at least two; otherwise use only the single root.
* At \(q_2=(T+9)(T+14)(T^2+23T+45)\), verify that both \(\Delta\) and the chosen \(E\), and both their \(r\)-derivatives, vanish at the genuine common label \(r=2\) in every component. Then the null power vector and its derivative at \(2\) are independent. Every shifted row annihilates both, since each row polynomial has the same double root. This proves order at least two irrespective of specialized degree.
* At \(T=5\) check both distinct roots \(r=1,19\) against both genuine row polynomials, giving order at least two of the \(T-5\) factor.

In each case rank loss \(k\) gives vanishing order at least \(k\) of the determinant over the splitting field, by constant row operations at the particular scale root that leave \(k\) rows divisible by its linear scale factor. The scale polynomials are checked disjoint and squarefree. Thus exact division by \(q_0^{k_0}q_2^2(T-5)^2\), \(k_0=1\) or \(2\) as directly paid, leaves a projection of degree at most 74 or 70, respectively, when restricted **outside these three separately treated scale sets**. No claim is made about a different \(r\) on a known scale from this factor stripping itself.

Finally intersect the resulting small polynomial with the [exact admitted scale envelope](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts/README.md#2-how-to-apply-the-records-without-building-a-large-polynomial) by the 11 already authenticated scale arrays and small gcd/lcm operations. Removing shared known-scale factors is only the stated outside-the-three-sets restriction. A remaining scale is a necessary candidate, not an actual \(r\) or solution. If the complement gcd is constant, only the specified outside-scope part is excluded. If no nondividing pair was found, the selector did not test any such projection.

## Held one shot

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 14s python3 replay.py /path/to/ai-generated/research

Standard library only. Caps: 10 seconds wall, 8 seconds CPU, 128 MiB address space, 16 KiB file output and 256 KiB authenticated reads. Three bounded remainders, at most one coefficient determinant, no new scale factorization, no full old scale product and no \(F,M\). Input, degree or cap failure is not mathematical evidence. No worker execution.
