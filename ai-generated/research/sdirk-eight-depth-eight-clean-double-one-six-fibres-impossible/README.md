# No ordinary nine-clean forward-double-one tableau at true depth eight

Over any characteristic-zero field, an ordinary order-eight tableau with at most ten stages, common nonzero diagonal g, true active depth eight and sole **forward** double at height one cannot have δ=Ac−c²/2 supported only at the source. This excludes the full residual ordinary-nine-clean layout, not merely generic points or real embeddings of the diagonal. The all-dirty forward double remains possible.

## Original forbidden ratio lines, before reducing anything

Use the independently reconstructed [six-field cover and its four true incidence equations](../sdirk-eight-depth-eight-clean-double-one-six-field-cover/README.md), with g in its original coordinate. Fix a single candidate factor f and work in K=Q[g]/(f). For any characteristic-zero solution with that factor there is an embedding of exactly this field; an order on the field or a specified sign of any algebraic conjugate is neither needed nor assumed. In K[v] the physical D42(g,v)=0 is degree 18. [lines.json](lines.json) supplies each *monic* forbidden line v+u(g), its coefficient represented by an explicit numerator and positive integer denominator in the original g. For the three cubics the numbers 2,1,0 below are the values of the ratio v, not diagonal roots. All statements in the table are verified by **exact divisions in K[v]**, independent of the finite-place checks.

| Diagonal factor | Forbidden original ratio equation at v=−u | Exact multiplicity in D42 | Degree remaining |
|---|---|---:|---:|
| 72 | L(g,v)=0 | 1 | 17 |
| 42 | L(g,v)=0 | 3 | 15 |
| 84 | D9(g,v)=0 | 1 | 17 |
| 3:1 | v=2 | 1 | 17 |
| 3:2 | v=1 | 1 | 17 |
| 3:3 | v=0 | 1 | 17 |

The fact that these lines are forbidden comes, respectively, from the [live long norm](../sdirk-eight-depth-eight-double-first-live-long-norm/README.md), [complete D9 exclusion](../sdirk-eight-depth-eight-long-d9-impossible/README.md), [vertical 1 and 2 exclusions](../sdirk-eight-depth-eight-long-vertical-ends-impossible/README.md), and the true first signed consecutive hop in the [physical long cover](../sdirk-eight-depth-eight-clean-double-one-lost-long-feed/README.md). In particular no use is made of blanket disjointness of D42 and D48. For each K, let Z_f=D42/(v+u)^m, with m the displayed multiplicity. The next exact remainder is nonzero. The argument removes ONLY the literal forbidden line before reduction: any legal original ratio would be a root of Z_f, **even if it happened to reduce onto that forbidden line**.

## Two complete residue checks in each field

Each pair below gives a rational prime and the residue of g. The replays explicitly check degree retention and a simple root of f, all rational denominators used to evaluate u and Z_f, and that the displayed leading coefficient of Z_f is nonzero. The original degree and the leading-coefficient unit concern the full **remaining** polynomial, not its square-free part or its gcd with a modular constraint.

| Diagonal | (p,g; lc Z_f) first | (p,g; lc Z_f) second |
|---|---|---|
| 72 | (65537,20812;64412) | (786433,786283;421502) |
| 42 | (786433,354537;351368) | (1009,840;213) |
| 84 | (65537,41356;44028) | (1009,641;638) |
| 3:1 | (65537,62469;21335) | (786433,35684;73418) |
| 3:2 | (1013,657;459) | (1019,707;119) |
| 3:3 | (65537,59178;10863) | (1021,691;738) |

At each designated simple place take any extension to the field of a hypothetical tableau. The place can be chosen on the abstract embedded K regardless of which embedding is real. The monic normalization of Z_f is integral there and makes v integral before any remaining residue criterion is used. The actual finite x need not be integral: a common finite x of the four true equations makes their original fixed x-resultants vanish already over K[v]. The x-degrees of E,G,F₈₄,F₉₁ specialized **as polynomials in the indeterminate v** are exactly 3,3,13,14 at all twelve places; thus these original determinants reduce to the computed v-polynomials. Their subsequent values at an individual v retain the padded zero-leading cases automatically. No physical clock-map slope, physical weight, numerator master scale or v-difference is divided after specialization.

At each place the gcd of the entire residual Z_f with Res_x(E,F₈₄) is already one, including over every finite extension of the residue field. The full four-resultant gcd is one there as well. Thus no integral v, and hence no original tableau, exists over *any* of the six candidate diagonal fields. The additional height-three physical determinant was essential in producing the finite six-field cover; it is not needed a second time on these individual boundary fibres. A single designated place per irreducible f suffices; both complete places are checked separately.

## Assembly and limits

At exact depth eight, [the two first-height structural restrictions](../sdirk-eight-saturated-first-two-heights/README.md), the [actual 3/5 exclusion](../sdirk-eight-depth-eight-double-three-five-impossible/README.md) and the [central-double exclusion](../sdirk-eight-depth-eight-central-double-impossible/README.md) leave only true forward doubled heights 1,6,7; the cover/orientation for these three is established in the [long-front theorem](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md). At 6/7 the [ordinary-long clean exclusion](../sdirk-eight-depth-eight-clean-long-impossible/README.md) already forbids nine clean rows: their first ordinary nonsource row would have quadratic defect zero. At 1 the first row necessarily has δ₀=g²/2≠0, so nine zeros mean exactly the single-source support now excluded. The [combined physical zero census](../sdirk-eight-seven-zero-char-zero/README.md#combined-physical-count) and the separate [count-eight exclusion](../sdirk-eight-eight-zero-char-zero/README.md) leave zero or nine **individual** clean stages. Consequently every true depth-eight width-ten candidate is all-dirty.

Finally the [unconditional depth restriction](../sdirk-eight-width-ten-stability-pole-depth/README.md) gives precisely depth eight or nine, while [the earlier full-chain theorem](../sdirk-eight-depth-nine-clean-source-impossible/README.md) already forces all-dirty at depth nine. Thus **every width-ten characteristic-zero candidate for strict SDIRK order eight has δ_i≠0 at all ten individual stages**. This does not exclude any all-dirty tableau and does not construct one; the real minimum remains **10–11**.

Run `python3 -Bu certify.py`, `python3 -Bu direct.py` and `python3 -Bu kernel.py` with Python-FLINT 0.9.0. The direct reconstruction checks original Hasse derivatives through the first nonzero one and all four 166-point scalar determinant grids at each of the twelve places, with independent Newton interpolation and full remainder equality. Checked after full characteristic-zero line division, the results do not rely on guessing a factor from one chosen prime. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the [portable Init certificate](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightCleanSixFibres.lean) and separate public consumer. Its twelve lossless Bézout identities verify the finite arithmetic, not the entire tableau/depth reduction natively.
