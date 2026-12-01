# Depth eight at strict width ten: the doubled forward height cannot be 3 or 5

Over any characteristic-zero field, a lower triangular tableau of ordinary order ≥8, common nonzero diagonal g and at most ten stages **cannot have exact active depth eight with doubled true forward height 3 or 5**. Together with the [true head/sink restrictions](../sdirk-eight-saturated-first-two-heights/README.md), a depth-eight candidate can only double 1, 4, 6 or 7. The [unconditional depth floor](../sdirk-eight-depth-seven-source-only-impossible/README.md) is eight, not nine. Those four remaining depth-eight placements and depth nine are separate from this exclusion; the unrestricted real stage interval is unchanged at 10–11.

We use the [complete five-row projective precursor](../sdirk-eight-depth-eight-double-three-five-short-prefix-quartic/README.md), which retains the silent signed third rows, singular source feed system, and all possible first-ratio and clock phases. As there, short means the fixed side double at label 3 and long means the fixed side double at label 5; this does not demand the complementary cover give every actual reverse height. All ordinary weights are individual, no cancellation of pooled masses.

## Why both complete places test every original characteristic-zero case

By the precursor, u is a root of a single original irreducible f₁₅₀. It suffices to work with its abstract number field ℚ[u]/f₁₅₀ regardless of which actual real or non-real conjugate a physical tableau uses. At both places below its original degree is unchanged and the designated root is simple; equivalently lift that root in ℚ_p and embed the field there. Extend this place to the finite extension by the actual clock values whenever required (or take a valuation extending it further into the tableau field). No free tableau entry is assumed integral just from this choice.
```
p     u       g      v       five actual long clocks             five individual endpoint products
73    35      64     6       64,10,29,72,11                     44,10,69,30,3
83    53      45     16      45,18,74,41,37                     6,9,61,5,41
```
At either place the original Legendre quartic in g from the previous packet has its full degree and a unit leading coefficient. Thus every actual g is integral. Its residue must satisfy the complete necessary factor groups; their gcd with the quartic has degree one and gives precisely the g in the table. The independent literal replay in fact obtains that same linear gcd with the original short binary determinant alone. Now the original no-mark W(NNN), a polynomial of degree ≤3 in v, has full degree three at this g. Every actual v is integral. The complete gcd with the original short/long mapped trilinears in v has degree one, giving exactly the stated v. These are proofs against *all* possible roots in the algebraic residue closure, not searches limited to the ground prime field. The same place covers arbitrary extensions of the original number field; choosing a second good place gives an independent repeat, not a claim that every physical real root must reduce to two different fixed roots at the same place.

In the earlier notation D=W(NIN) is now a unit; the middle short clocks can be recovered as a=W(NCN)/D and b=W(NNC)/D. Thus the five long clocks through fixed label 4 really are
```
c=(g, g(1+v), g(1+2v), 1−b, 1−a).
```
They all have integral values and pairwise unit differences at each proof place.

## An actual supporting row on five original sites

Let M be the long strict matrix, Y its clock, z its actual starting vector. Take the transposed short third-grade column R₄=(N_short V_u)ᵀ. It starts at short fixed label ≥4 before transposing, and is therefore zero beyond the first five long singleton sites. For j=0,…,4 put R_j=R₄ M^(4−j); it vanishes beyond long label j. From the true reads R_j Yᵏz, k=0,…,j, recover the individual products w_j(i)=R_j(i)z_i at those j+1 clocks by the unit Vandermonde. The grade total is 3+(4−j)+k≤7. Every w_j(j) is a unit, as shown above. In particular every original z_i on the long five-site block is nonzero in the original field, even in the signed direction. This does not yet mean the separate unknown physical weight z_i is a unit of the chosen valuation.

Normalize only that block: M̂_ij=M_ij z_j/z_i. The true finite rows give w_j M̂=w_(j−1). These equations recover every actual normalized tap within the block by its unit pivotal w_j(j), hence integrally at the place; the observed row sums are c_i−g. The five genuine normalized defect values
```
d_i = g c_i + ∑_{j<i} M̂_ij c_j − c_i²/2
```
are thus known without normalizing anything outside it. The linear control ∑ w₄(i)d_i is zero at both places. However the actual square residual ∑ w₄(i)d_i² is **34 modulo 73 and 47 modulo 83**.

* If forward height 5 is doubled, the long side is ordinary. The ordinary pointwise square of its quadratic defect has zero profile and grade four; the actual short signed row R₄ has grade three. Their pairing must vanish. This excludes **every** original height-5 double, including silent output weights and an undetected short signed row.
* If forward height 3 is doubled and Bd_f≠0 for the original forward defect d_f, the long side is signed. Use the [saturated transported square](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md): Bd_f=α d′ for the actual signed quadratic defect, α≠0, and B(d_f²)/α² lies in signed Z₄. At each of these five now-proved live entries it equals (d′_i)²/b_i=b_i d_i². The short R₄ is a genuine original forward feature of grade three, so its pairing with this signed zero-profile vector vanishes. It has no support off that block. This is exactly the same nonzero tested sum. Nothing here asserts arbitrary signed rows are closed under pointwise products.

## Undetected ordinary short rows: a different contradiction

It remains to consider original forward double 3 with Bd_f=0. The precursor's **ordinary-only** product, together with the sum, gives the two actual normalized shifts w at short label 3 as roots of the true monic quadratic. Its product denominator T(u) is a unit at both places; the true roots are integral. Both are included, with no choice about which of the two physical rows is named first. They specialize distinctly: w=3,69 at p=73, or 3,22 at p=83. The ordinary grade-three row equations used in the precursor (ordinary initial entry one here) determine the actual three strict taps into the source, first and second stage. The two-by-two determinant used after the row sum is a unit at *both* roots. The normalized defect is (1+2w−w²)/2 + ∑ p_j h_j. Its denominator-cleared numerator is coprime to the full monic quadratic at the place; in the direct physical solve both values are 57 mod 73, or both are 70 mod 83. The source and first two singleton defects are respectively 37,7,37 or 42,60,80. All five actual early original defects are nonzero in the original field. The omitted common physical factor g² is a unit.

Therefore **all five early individual weights are zero** under Bd_f=0. The only possible ordinary support clocks are the reflections 1−c_i of the five known long nodes (it is unnecessary to prove every one is live). Their monic nodal product P(s)=∏(s−(1−c_i)) must have zero integral on [0,1] by ordinary quadrature through degree seven. But this is 42 mod 73 or 27 mod 83. Both contradict a physical equality, independently of the unsupported signed square in this case. This completes the two placements without any positivity premise.

## Replays and formalization scope

`python3 -Bu certify.py` (python-flint 0.9.0) recomputes the original field projection groups, both full-degree physical lift chains, all local endpoint products and taps, both third-clock roots, both original-square computations and both late nodal integrals. `python3 -Bu direct.py` independently obtains the linear g and v gates from literal tree-factorial words and full polynomial gcds; it recovers each supported row by Lagrange cardinal polynomials, solves all five row-shift equations simultaneously for each strict column, solves the true three-tap short rows directly, and integrates the five-node polynomial by a separate degree-five rational quadrature rule. Both [place records](controls.json) agree.

`python3 -Bu kernel.py` verifies the transport into the [portable stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightThreeFiveImpossible.lean). `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds it and its public import. This kernel gate checks both places' tap/defect identities, nonzero individual pivots, vanishing first residual and nonvanishing square, the complete two-root numerator veto and the true final integral. The projective flag and characteristic-zero tableau implication are a source proof, not an end-to-end native HasOrder theorem.
