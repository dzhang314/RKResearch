# No positive diagonal valuation at 786433 for a width-ten order-eight strict SDIRK

**Theorem.** Let a strict SDIRK of ordinary order at least eight have at most ten stages over a characteristic-zero field. At a place above p = 786433 its nonzero diagonal γ cannot have positive valuation. Together with the [nonunit](../sdirk-eight-width-ten-no-unit-diagonal-at-786433/README.md) and [nonnegative](../sdirk-eight-width-ten-no-negative-diagonal-valuation-at-786433/README.md) theorems at this *same* prime, this is a contradiction. Thus at least **eleven** stages are necessary over every characteristic-zero field. The [independent native 11-stage real construction](../../lean/evidence/reviewed-native-sdirk118-witness-20261125/README.md) attains the lower bound. The real minimum for ordinary order at least eight in the strict SDIRK class is eleven. No eleven-stage rational upper bound or positive-characteristic lower bound follows from this argument.

## Original tableau and place

The [global physical reconstruction](../sdirk-eight-width-ten-global-tableau-count/README.md) applies to every such putative tableau, not just a regular chart imposed as a new hypothesis. In particular its entries lie in a number field; its forward and reverse original opening ratios u,v are unequal, and its actual clock and even pencils have rank three in characteristic zero. Choose any extension of the p-adic valuation to an algebraic closure of the coefficient field inside an algebraic closure of ℚₚ. Write σ=u+v, π=uv, t=γ. Throughout this packet t≠0 and v(t)>0. A bar denotes reduction of an integral coordinate. The two complementary valuation theorems use the same physical premises. Algebraic references can always be adjoined to a finite extension. No comparison with real signs or lifting of positive characteristics into characteristic zero is used.

The [six-projection source](../sdirk-eight-width-ten-six-projective-residue-obstructions/README.md) proves the ten integer equations used here: S,G,H₋,H₊, both symmetric/skew versions for clock pairs (0,1),(0,2), and both versions for spatial pencil pair (0,1). In the transcript their last six names are extra010/011, extra020/021 and qrank010/011. These are necessary equations in the **original** number field; original denominator factors, removed projective factors, and the exclusion u=v are paid in that source and its predecessors. Neither numerical rank nor any residue-rank assumption is imposed below. In particular, this proof does not divide by a clock collision, a first-class residue, a prospective weight, or any limiting slope in a finite field.

## Exhaustive first split

Normalize [σ:π:1] over the valuation ring. In the integral pair chart set

    L₁=σ−π−1,    L₂=2σ−π−4,
    C=6σ²−12σπ−18σ+4π²+24π+9.

Exactly over ℤ, S(0,σ,π) is a p-unit constant times L₁⁶L₂⁶C³. Also G(0,σ,π)=L₂²G₁₁ with G₁₁ of total degree 11, not divisible by L₂. Test the reduction (1) L₂=0, then (2) L₁=0 but L₂≠0, and otherwise (3) C=0 with L₂≠0. In (3), dividing by the residue L₂² is legitimate; in (1) it is not used. Overlap may be checked twice but cannot be lost.

If the pair is not integral, the omitted point [1:0:0] cannot occur: the σ¹⁸ coefficient of S(0,σ,π) is a p-unit. Thus a=σ/π is integral and l=1/π has positive valuation. Homogenize **each** original F separately as l^m F(t,a/l,1/l), where m is its true total (σ,π)-degree. At t=l=0 the first face in a has exactly the factors (a−1)⁶, (2a−1)⁶, (3a²−6a+2)³, with unit leading coefficient, distinct squarefree underlying factors modulo p. These are the remaining three first charts, including the two conjugate quadratic roots.

## Full joint residue-centre census

For each retained finite two-coordinate cut, the verifier takes the original integer resultant of the first two equations; the retained univariate degree survives at p. A finite common point implies that its first coordinate is a root of this resultant, without a leading-coefficient assumption at that point. On **every** irreducible residual factor, reduce all original equations at the corresponding coordinate and take their common gcd in the second coordinate. Count the distinct roots over the algebraic closure, not the degree with multiplicity. No zero fibre polynomial is mistaken for an empty fibre. The literal replay eliminates the opposite coordinate. Both routes independently count 19 joint conic points and 23 joint weighted L₂ points; both projection degrees are respectively 22 and 102.

Separately over ℚ, factor the first resultant and take the common partner gcd over each actual number field. Recover all original reference pairs via the separating primitive element r+cY, trying another c if its inversion does not give a linear gcd. Check each reference in **all original defining equations**. The presentation for each reference has degree-preserving, squarefree reduction; both decoded coordinates are p-integral. A separating linear form on the reference pairs has a characteristic polynomial of the full joint degree, retaining degree and squarefreeness modulo p across the product of all fields. Thus the references account for at least 19 or 23 *distinct* reduced points, respectively, and the independent residue gcd census gives the matching upper bound. This comparison is on the same ordered pair, not on separate projection supports. By simple-root lifting every reference needed by a specific residual pair exists in the algebraic closure of the valued field, even when the physical tableau field itself is ramified. It is a centre for recentering; the physical tableau is not asserted equal to it.

### Finite L₁ or conic

On L₁ use r=π, σ=1+r. The full G restriction has degree 13. Its factor r−2 has multiplicity two and belongs to L₂=0. The other reduced factors are

    r−1,  r²−2r−1,  2r²−6r+3,  4r³−12r²+3r+2,  r³−4r²−r+2.

Their full degrees, squarefree parts, pairwise disjointness and original leading unit are checked. For a lift r₀ of a chosen residue, substitute σ=1+r₀+z+y, π=r₀+z. The degree-one centre dies on its first projective tangent; for each other field a unique exact reference direction is followed three times and the next full projective tangent is empty.

For C=G₁₁=0, the original projected factors in σ are

    4σ⁴−40σ³+128σ²−140σ+25,
    32σ⁶−480σ⁵+2784σ⁴−7888σ³+11226σ²−7230σ+1439,
    8σ⁶−136σ⁵+844σ⁴−2352σ³+2874σ²−1106σ−193,
    σ−3,  2σ²−10σ+11.

The first three have a unique partner in their own field, the fourth has the repeated partner π=3/2, and the last has π=σ−1 (already handled by the L₁ residue chart). All four nondelegated reference fields have empty first projective tangents. Absolute distinct-field degrees 4+6+6+1+2=19 agree with the joint census; the double partner was counted once, not discarded.

### Finite L₂, including zero and coincident displacements

Put x=σ, w=π−2σ+4, so v(w)>0 or w=0. In the full exact pair S(t,x,2x−4+w), G(t,x,2x−4+w), every occurring tⁱxʲwᵏ has i+2k≥12,4 respectively. At t=0 the w⁶ and w² coefficient polynomials are p-unit multiples of

    (x−3)⁶(2x²−14x+23)³,
    (3x−8)²(x³−9x²+24x−19)²(x−4)³.

Their squarefree supports are coprime, even by an integer polynomial Bézout identity with constant 1. If w≠0 and v(w)<2v(t), choose the equation with unit indicated coefficient at the actual residue x. Divide by w⁶ or w². For a monomial with k below the reference exponent d, i≥2(d−k) gives strictly positive residual valuation; if k≥d, equality only contributes when i=0,k=d. Because x is integral, reduction leaves precisely the displayed nonzero coefficient, a contradiction. So Y=w/t² is integral; for w=0 this holds without division by w and Y=0 is retained. For every original equation do the exact substitution w=t²Y and divide by the exact minimum t-power across its full integer support.

The original weighted S/G resultant in x has degree 102. At x≠4 write D=x−4; the following lists every reduced centre, with unions on the same x, not independent projected factors:

| Original x-field | Original reference values of Y |
|---|---|
| 2x²−14x+23=0 or x=3 | −8D, 568D |
| 3x−8=0 or x³−9x²+24x−19=0 | −224D, 504D, and both roots of Y²−240DY−80640D²=0 |
| x=4 | Y=0, with its repeated input equations kept |

There are eleven number-field pieces of absolute degrees 1,1,1,1,1,2,2,2,3,3,6. Every original reference satisfies the full weighted equations and all 23 reduced pairs are accounted as above. All but (4,0) close immediately or after one uniquely lifted tangent. At (4,0) use displacements (t,Y,x−4). The only possible projective directions are [1:0:0], [0:1:1/504], [0:1:−1/224]. These include directions with t=0 *in the projective tangent*, though the actual t remains nonzero. At each recentered point the full next tangent is empty. No cancellation of a repeated physical clock was used.

### Infinite ratio charts

For a root a₀ of 3a²−6a+2, use (t,l,a−a₀). There are two lifted field families of directions, each absolute degree two; both are eliminated at the next tangent for all residue embeddings. At a₀=1, only [0:0:1] survives initially. With z=a−1 as the exceptional parameter, the next two reference directions read t/z²=1/8, l/z²=1/4 or 1/8. Each has one further unique reference slope and then an empty tangent. Original exact direction checks, full residue counts, and the disjoint omitted-coordinate loci are performed at each step.

At a₀=1/2, put h=a−1/2−2l. After clearing a power of 2, inspect every original S monomial in (t,l,h); its exponent is componentwise above some (2j,0,6−j), 0≤j≤6. All seven displayed coefficients are p-units. Thus if h≠0 and v(h)<2v(t), h⁶ is uniquely lowest; if v(h)>2v(t), t¹² is uniquely lowest. Any additional power of l has positive valuation. If h=0, S(t,l,0)/t¹² reduces to the same nonzero unit. Consequently h/t² is a unit. Substitute h=t²Y, dividing each full homogenized equation by exactly its least t-power. At t=l=0 the entire joint Y-gcd over ℚ and modulo p, with matching degree six and unit scale, is

    (Y²+60Y−5040)(Y−56)²(Y+126)².

All distinct underlying factors retain full squarefree degree and are pairwise coprime modulo p. The quadratic centre and *both* repeated rational centres have empty full first projective tangents. The p-unit tests of all seven normalized Newton coefficients and this exact factorization are independently represented in the stock arithmetic receipt.

## Projective tangent proof and ramification guards

At any lifted centre, substitute its exact coordinates in the original polynomial equations. In three small variables compute their lowest homogeneous blocks over the original number field **before reduction**. This is justified over any ramification index: choose a nonzero coordinate with smallest valuation and divide each polynomial by that coordinate to its exact lowest total degree. The normalized variables are integral with at least one unit. All full Taylor coefficients are integral, since the original polynomials are integral, centre polynomials have unit leading coefficients, and every substituted reference coordinate has p-unit denominator. Therefore every higher-degree term vanishes in reduction, even when the valuations need not be integers in the normalization v(p)=1. An individual first block may lose coefficients; only the actual reduced blocks are tested. The small local vector cannot be identically zero: initially it contains t≠0, and each blowup retains the selected nonzero exceptional coordinate.

The fast path uses a genuinely linear first block with a pivot that is a unit at **each** place above p. Project along that block, compute the common homogeneous binary support including the omitted point, and compare with the exact original gcd. Only an empty support or one common exact reference slope (possibly with multiplicity, but its entire residue support checked) is accepted. A coordinate permutation simply changes which current coordinate is the exceptional parameter. Every accepted slope has p-unit denominators; neither the matrix rank nor the physical equality of higher lifts is presumed.

The second path checks all normalized charts. In the first chart a nonzero fixed-degree pair resultant yields a complete finite projected support: for total degrees d,e and eliminated degrees m,n the interpolation bound is dn+em−mn. All leading-degree drops in the fixed-size resultants are included; additional evaluation points validate the interpolation. If instead an equation is already independent of the eliminated coordinate, its whole polynomial is a valid projection. On each squarefree quotient every nonunit gcd pivot splits the modulus into both factors. Take the gcd of **all** equations and then its derivative to count each distinct partner, including repeated roots. Check the full remaining binary axis and its omitted endpoint. The second replay reverses the two affine projection variables, shifts the interpolation stencil, and transposes the original two-variable Taylor expansion.

When this true projective special fibre is nonempty, reconstruct all candidate directions from the original characteristic-zero first blocks. For every child explicitly evaluate every original homogeneous block and check the map from the parent defining polynomial. Compare total absolute degree with the independent full count of distinct special directions, and require a full-degree squarefree separating characteristic polynomial, including the parent reference generator. This gives a bijection on all embeddings, not just a selected good prime of the parent field. Simple-root lifting identifies the same already chosen parent lift. Normalized charts have a leading coordinate 1 and earlier omitted coordinates exactly 0, so their disjointness survives reduction. Substitute the two exact reference slopes and divide by the exceptional power computed anew from that block. If precision were too short to supply the lowest block after a blowup, the verifier would fail. Unknown terms beyond retained total degree B cannot fall below B+1−m after a degree-m normalization. Every needed terminal cone is empty.

## Independent replay and proof level

Use Python 3, python-flint 0.9.0 and NumPy. Keep the canonical repository sibling layout. The negative packet's base.py reconstructs the ten original physical tensors from the compact scalar model or, on the alternate path, from literal chronological tree coefficients, four clock evaluations, and original local fourth-stage rows. No stored residue section or precomputed positive-boundary cone is an input. This packet reuses the published exact-number-field Taylor operations and squarefree split routines; the projected centre counts and local direction calculations are new.

    OPENBLAS_NUM_THREADS=1 python3 -Bu driver.py
    OPENBLAS_NUM_THREADS=1 python3 -Bu driver.py --literal
    python3 -Bu kernel.py
    python3 -Bu stock.py /absolute/path/to/lean /tmp/isolated-positive-stock

Allow approximately 5–10 minutes for each full source route depending on shared load. Optional --finite-only or --infinity-only localizes a diagnostic; neither alone establishes the packet. Verify SOURCE-SHA256SUMS and SHA256SUMS in this directory. The committed transcript files remove trailing horizontal whitespace from each output line; compare fresh output after that normalization. The stock Init module proves only the displayed integer Bézout, degree-six coefficient arithmetic and 19/23 bookkeeping. The RK lower theorem and valued-field geometry here are source mathematics plus exact reproducible certificates, **not** a full native Lean proof. The eleven-stage upper witness is a separate native mathematical theorem.

Direct dependency manifest SHA-256 pins (the public baseline contains their transitive antecedents):

- Negative valuation and arithmetic utilities: 51d67109b592aac0cb844c6d512d6969a1778f29689f0286c1717a1194a601f3.
- No residue-unit diagonal: d3b1d21a252dd1db6d1e5b38678a699344a21b24725bc14c552a13a62027852c.
- Ramified one-sixth fibre: 0030a45fdd2b609403bc49e12feb1160dd6148557ba996d36544fc68c5c1b109.
- Six projective integral obstructions: 013ecf3a700f800911e3db6ecb79a0ac95ab47e76062fd7404037a87d221362e.
