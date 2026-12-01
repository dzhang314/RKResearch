# No degree-one diagonal residue at two places for strict width ten

For every true order-eight strict SDIRK table of width ≤10, at either prime
**p=786433 or 1179649**, its diagonal γ cannot be a valuation unit with residue in the prime field ℤ/p. This applies to **every** place of its algebraic coefficient field above p, ramified or unramified, and does not require unit tableau coefficients or residue-degree-one for the coefficient field as a whole. In particular a hypothetical rational γ=A/B, with A,B coprime integers, would require
**786433·1179649 dividing AB**, hence **max(|A|,|B|)≥1179649**. Neither an arbitrary rational diagonal nor all real width-ten tables are excluded.

Use the [physical full-chain guard](../sdirk-eight-width-ten-global-tableau-count/README.md), the [two original ternary-resultant reductions](../sdirk-eight-width-ten-no-small-degree-eight-diagonal/README.md) and the [integral true-fourth clock-row wedges](../sdirk-eight-width-ten-six-projective-residue-obstructions/README.md). Only three individual tests are needed from the last construction: the uncombined clock-row pair resultants in even parity E₀₁,E₀₂, and the 01 spatial even-fit wedge in odd parity Q₀₁⁻. Its sixfold resultant interpolation or degree-90 census is **not** required here. Both sources of physical information may be used after reduction irrespective of lost clock/even ranks there. No original-field division by a residue pivot takes place.

## Every nonzero prime-field gamma, full projective same-point support

Take gcd(X^p−X,C) of the two original fourth-projection gcd C and X^p−X (in practice its remainder): the nonzero residue list has nine entries at the first prime and six at the second. For each projective γ fibre of the seven **individual** equations S,G,H₋,H₊,E₀₁,E₀₂,Q₀₁⁻ homogenized in σ,π, the binary top forms have no common projective zero, checking the separate endpoint. This step includes p=1179649, γ=1147294, where the four S,G,H equations **alone** do have an infinite ratio point: all the clock-row wedges vanish there, but Q₀₁⁻ does not. In the affine chart, project each pair of bivariate equations along π then intersect all resultant roots. At every possible σ, enforce simultaneous vanishing by taking the genuine common gcd in π over its full residue field. This does not presume that independent resultant witnesses agree, that σ separates the fibre, or that isolated roots have multiplicity one. The direct replay swaps the two affine coordinates as a second elimination.

The only common (γ,σ,π) at either place with γ in the nonzero prime field is **(1/6,4,4)**. For an actual tableau choose any extension of the place from the diagonal field to a (finite) coefficient field. The schematic equations are integral. Homogenize the genuine pair as [σ:π:1] and rescale by a coordinate of smallest valuation to take its projective reduction. The complete same-point calculation forces its third coordinate to be a unit relative to the others and the reduced affine pair to equal (4,4). This argument does not assume the original tableau entries or ordered ratios integral.

## Isolating the entire one-sixth tube, not just the exact rational number

Write Z=(γ−1/6,σ−4,π−4). For t=S,G,E₀₁ multiply its complete Taylor polynomial about the indicated **exact rational** centre by 6^degγ(t). Coefficients of total degree less than 1,2,3 respectively are zero in ℤ, as verified by the binomial shift. The first nonzero homogeneous blocks have integer contents nonzero modulo both primes; primitive division therefore does not change their residue vanishing loci. The block of S is a linear equation with unit π-coefficient. Eliminate that coordinate from the two remaining blocks. Their precise binary gcd is one and a full-degree coefficient excludes the other projective endpoint. The second route switches the two remaining direction coordinates. Thus the three first homogeneous equations have no common nonzero residue direction even after arbitrary extension of the residue field. This is a statement about original Taylor orders, not merely the derivatives of a reduced polynomial.

If an original solution reducing to that centre were different from it, choose a nonzero coordinate δ of Z of smallest valuation. Its valuation is strictly positive and all Zᵢ/δ are integral, at least one a unit. Divide each full equation by δ to its own initial degree and reduce. All higher Taylor terms disappear and the three exact first blocks vanish at the same nonzero projective residual direction, a contradiction. This uses no value-group normalization, complete unramified lift, distinct ordered reductions or nonzero derivative at the double ratio. The exact centre itself has u=v=2 and γ=1/6, contrary to either the original unequal-ratio guard or the [exact sixth-diagonal theorem](../sdirk-eight-depth-nine-sixth-diagonal-impossible/README.md). Therefore every such residue place is impossible. For rational γ the residue of a unit at p is automatically in the prime field; hence the product and height corollaries.

## Replaying

Python 3, python-flint 0.9.0, NumPy and the dependencies of the linked sibling packets:

    OPENBLAS_NUM_THREADS=1 python3 -Bu tubes.py
    OPENBLAS_NUM_THREADS=1 python3 -Bu tubes.py --literal
    python3 -Bu kernel.py
    python3 -Bu stock.py /absolute/path/to/lean /tmp/isolated-width-ten-unit-stock

The first run uses compact moments and direct integer initial-block computations. The second rebuilds from actual rooted words, direct tap determinants and five-row Sylvester determinants, projects the other affine coordinate, and uses the complementary tangent chart. Stored logs list every nonzero base-field argument. The stock module checks only the scalar residue, finite-support and integer-divisibility bookkeeping; it does not formalize the valued proof.
