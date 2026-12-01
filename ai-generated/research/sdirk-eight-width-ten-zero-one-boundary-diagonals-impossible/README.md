# Every nonzero diagonal on the original ratio-0 or ratio-1 projection is impossible

For ordinary order at least eight and width at most ten, over **any characteristic-zero field**, a lower triangular tableau with common nonzero diagonal γ cannot have γ equal to any root of the two original nonzero forbidden-axis diagonal projections below. This excludes **1,446 distinct algebraic values, including 444 real values**, without requiring either actual initial ratio to equal 0 or 1. Both opening ratios, all remaining taps and all weights are unrestricted subject to the original tableau hypotheses. Neither an arbitrary algebraic diagonal nor the ten-versus-eleven real minimum is decided here.

## Exactly which diagonals?

Use the [original symmetric clock and even Segres S,G](../sdirk-eight-width-ten-global-tableau-count/README.md), σ=u+v, π=uv in the two physical forward and signed-reverse initial ratios. For a=0,1 put

    Aₐ(γ) = primitive Res_t(S(γ,a+t,at), G(γ,a+t,at)) ∈ ℤ[γ].

The two fixed ratio-degrees in t are 18 and 15. An arbitrarily chosen tableau does **not** have to have one of these boundary diagonals. Rather, no tableau exists at any nonzero γ that does lie on either entire projection, even if a purported solution has both ratios different from a. The following are the original factorizations up to primitive positive sign; P_d denotes the specific degree-d primitive polynomial rebuilt by fields.py, not every degree-d number:

| Axis | Factorization | Real roots of the nonzero irreducibles |
| --- | --- | --- |
| a=0 | γ²⁴ P₇₉ P₅₇₅ | 39, 181 |
| a=1 | γ⁷⁸ P₈₇ P₇₀₅ | 37, 187 |

All factors occur once apart from γ, and the four degrees distinguish the irreducibles. Independently of integer factorization, a direct modular degree-pattern proof of irreducibility is included: at a succession of primes with full degree and squarefree reduction, every proper rational factor degree must be a subset sum of the finite-field irreducible degrees. Intersecting these sets leaves only 0 and d for each given original P_d. Source hashes of the full ascending coefficients are in the transcript. The literal control rebuilds the *ordered* clock and even polynomials, substitutes u=a before the projection, and interpolates the original padded univariate integer determinant up to a proved coefficient-degree bound with an extra unused sample. No irreducible field or valuation is chosen from a numerical zero. The real counts split the positive and negative reciprocal axes at absolute value one and recursively certify every interval with zero or one Descartes variation; each one-sign-change interval also brackets a genuine sign change. No endpoints are rational roots of these irreducible polynomials.

## Full physical fibre at the selected places

Any true tableau satisfies the two Segres together with **both** original fourth tests H₋ and H₊. They are obtained from the [pole-free forward and reverse F](../sdirk-eight-width-ten-global-tableau-count/README.md) as (F(u,v)−F(v,u))/(u−v) and F(u,v)+F(v,u), followed by primitive normalization and symmetric rewriting. The opposite tests are necessary at the **same** pair σ,π; testing their independent γ-projections alone would not check this. Every true candidate has u≠v and u,v∉{0,1,2}, by the [full-chain and rank results](../sdirk-eight-depth-nine-clock-rank-three/README.md). Nothing licenses assuming these inequalities persist modulo a prime.

For each of the four irreducible P_d, each of the following two places separately suffices. Every listed P_d has full degree, squarefree reduction, and the indicated simple root g:

| d | (p,g) | Full projective common support in (σ,π) |
| ---: | --- | --- |
| 79 | (100267,47447), (100537,66234) | one point, π=0 |
| 575 | (100003,68388), (100151,37645) | empty |
| 87 | (100003,32812), (100267,54356) | one point, σ−π−1=0 |
| 705 | (100003,79523), (100151,37729) | empty |

Each source calculation checks the line at infinity using **all four** fixed-degree leading binary forms, including [1:0]. In the finite chart pairwise eliminants constrain the projection, and at every remaining irreducible factor the joint gcd of all four original polynomials constrains the other coordinate. Thus coincident projection values are not confused with a shared point. The independent route reverses the eliminated coordinate and uses mixed fourth equations as well as the original equations. No nonzero physical coefficient is inverted on a reduction where it has not been proved a unit.

For any root γ of a given P_d, irreducibility identifies ℚ(γ) with its quotient field. Choose the embedding at one listed simple p-root, via Hensel's lemma, and extend the p-adic valuation to an algebraic closure containing all proposed tableau coefficients. Those coefficients are algebraic by the [global width-ten theorem](../sdirk-eight-width-ten-global-tableau-count/README.md). This argument applies to every conjugate of γ and does not require individual tableau coefficients, or even σ,π a priori, to be integral. The pair defines a point of the projective plane, so normalize a homogeneous coordinate vector over the valuation ring before reducing S,G,H₋,H₊. In the empty cases this already contradicts the full projective computation. In the other two cases no joint point is at infinity, so the actual affine pair is integral and reduces to the displayed unique point. **A guard that reduces to zero is not itself a contradiction.**

To lift the forbidden line in the original characteristic-zero field, note that Aₐ(γ)=0 exactly. At the selected residue place both restricted polynomials retain full t-degrees 18 and 15, and their common gcd has degree one. Their original resultant-zero implication gives a common t in the algebraic closure, and the unit leading coefficients force it to be finite and integral. Its reduction is exactly that single restricted common root. Accordingly the true ordinary S,G have an original forbidden pair (a+t,at) reducing to the same point as any purported actual pair.

At that point the full 2×2 Jacobian ∂(S,G)/∂(σ,π) is a unit: 63,207 or 78,369 mod the two degree-79 places, and 24,928 or 48,931 mod the two degree-87 places. Consequently **any two integral S,G lifts at this same fixed original γ and with the same reduction coincide**, even in a ramified extension. Subtract their two polynomial equations in succession in the two coordinates: the resulting two-by-two matrix of polynomial divided differences reduces to the stated Jacobian, regardless of whether a coordinate is already equal. Its determinant is a unit in that valuation ring, hence both coordinate differences vanish. No reduction-to-characteristic-zero equality of raw weights or Hensel uniqueness with a varying γ is being presumed. It follows that the actual pair equals the *original* forbidden pair; its unordered roots include a=0 or 1. This excludes the remaining two fields.

## Replay

From this directory with Python 3, python-flint 0.9.0 and the SymPy used by the source siblings:

    python3 -Bu certify.py
    python3 -Bu direct.py
    python3 -Bu kernel.py
    python3 -Bu stock.py /absolute/path/to/lean /tmp/isolated-zero-one-stock

Each Python route typically takes less than three minutes on one core. The only bundled Lean claim is the arithmetic of the four explicit unit inverses and the two root totals. The original projection, irreducibility, real-root counts and local lifting argument are documented source mathematics plus the exact Python replays.
