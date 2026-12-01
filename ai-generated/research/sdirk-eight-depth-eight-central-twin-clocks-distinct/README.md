# The two true central clocks of a depth-eight tableau cannot coincide

Over any characteristic-zero field, consider an ordinary order-at-least-eight lower triangular RK tableau with a common nonzero diagonal γ and at most ten stages. Suppose the active strict graph has depth eight and its unique doubled **true forward height is 4**. The clocks of those two physical stages are **distinct**. The two central carriers were already known to be [invertible](../sdirk-eight-depth-eight-central-carriers-and-finite-clocks/README.md), including in hypothetical repeated-eigenvalue cases; the result here proves that the actual monic clock quadratic is squarefree. There is no requirement that the two end ratios differ, that all weights be nonzero, or that the other clocks be distinct. This is not an exclusion of distinct central clocks, of the central layout as a whole, or of ten stages. In particular the real minimum remains in **10–11**.

## Three genuine marks only in the repeated-clock case

Use the two [physical grade-two accelerators and their exact word integrals](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md). Call the ordinary column H and the signed row H*. The latter uses Nᵀ, I−C, original b and terminal 1ᵀ in the complements of the fixed forward heights, not a transpose divided by individual weights. In forward heights, H is supported at ≥3 and H* at ≤5. Let W(w)=8! H* w H, with slots written **input-to-output**, and N=A−γI. The [noncancellation theorem](../sdirk-eight-depth-eight-central-noncancellation/README.md) gives D=W(INN)=W(NIN)=W(NNI)≠0, γ-normalized first shifts u,v neither 1 nor 2 and both third singleton heads live. The actual first shifts are nonzero by their single nonzero adjacent edges and, at the signed end, the first individual-weight pivot. Hence neither ratio equals 0 either.

Write Y=2C−I, and Uᵢ for the three-slot read with Y at slot i and N elsewhere, numbering 0,1,2. If all physical clocks at height 3+i coincide, the mark Y−(2c₃₊ᵢ−1)I advances the minimum height from ≥3+i to ≥4+i. The corresponding one-mark identity gives Uᵢ=D(2c₃₊ᵢ−1). For a subset A of slots, write K_A for the polynomial W with DY−UᵢI in each marked slot and N elsewhere; all letters are expanded before elimination. M=W(NNN)=0 from support. The marks 0 and 2 are always allowed. **Only on the equal-central-clock subcase** is 1 allowed too: it then kills both physical stages of height 4. Thus a repeated central clock implies all five original equations
```
M = K01 = K12 = K02 = K012 = 0.
```
All stay within the paid grade 2+3+2=7. The ordinary integral model produces integer polynomials in γ,u,v. Exchanging u,v reflects Y to −Y: it swaps K01,K12, preserves M,K02, and negates K012. No equality of raw forward/reverse weights is involved.

## Exact covering projections, including isolated intersections

**Equal end ratios.** Setting u=v outright in M,K01,K02, the gcd of the two original u-resultants of M against the other two is γ⁴⁸ f₂₄ f₁₂₀² f₃₃₆³ up to a nonzero rational constant. No u−v denominator is used on this chart. The four irreducible cubics needed in total are identified by leading coefficient:
```
 f24  =  24γ³ −  36γ² + 12γ − 1
 f120 = 120γ³ −  90γ² + 18γ − 1
 f210 = 210γ³ − 126γ² + 21γ − 1
 f336 = 336γ³ − 168γ² + 24γ − 1.
```

**Unequal end ratios.** Let σ=u+v, π=uv. Take the primitive symmetric polynomials
```
F = (M, K01+K12, (K01−K12)/(u−v), K02, K012/(u−v))
```
as elements of ℤ[γ,σ,π]. Both divisions have exact zero remainder and are used only for u≠v. For i=1,2,3,4 form Res_π(F₀,Fᵢ); its exact initial γ-power is 18,18,18,22 respectively. Divide by those powers and rational contents to get R₁,R₂,R₃,R₄ of bidegrees (72,27),(65,24),(72,27),(92,33). As γ≠0, a genuine finite projected point annihilates all four. The **one polynomial** R₃ factors as
```
  ±C₀³ C₁² C₂ C⋆,      deg C₀,C₁,C₂=(5,3),  deg C⋆=(42,9).
```
This covers every point, not just common curve components: any isolated intersection still lies on at least one of these factors. C꜀ is the unique factor of bidegree (5,3) in the exact gcd of F₀,F₃ on π꜀=c(σ−c). The factorization of this mark-02 projection **does not exclude C⋆ from the different-central-clock case**.

On C⋆, eliminate σ against R₁,R₂,R₄. The three original univariate primitive resultants have (degree, γ-order) equal to (1718,16), (1529,16), (2134,14). The first pair's gcd has degree 70 and order 16. The exact gcd of **all three** over ℚ is γ¹⁴. The two separate controls at 1009 and 1013 match all degrees and strict gcds. The original gcd alone excludes every point on C⋆ with γ≠0 **under all the repeated-middle mark equations**.

On C꜀ use the actual guard π−π꜀=(u−c)(v−c)≠0. Original substitutions at π꜀ show that **exactly** F₀,F₃ vanish identically on C꜀. Replace each of these two by the monic divided difference (F(π)−F(π꜀))/(π−π꜀). Leave the other three source equations unchanged, even at special intersections. For these five inputs take the four π-resultants versus the first, followed by the four σ-resultants against C꜀. Their complete exact gcds are:
| c | Degrees of the four γ-resultants | Original gcd up to rational scalar |
|---|---|---|
| 0 | 319,286,294,397 | γ³⁸ f₁₂₀ f₂₁₀² f₃₃₆ |
| 1 | 319,284,290,395 | γ⁴⁰ f₁₂₀² f₂₁₀³ |
| 2 | 329,298,298,411 | γ³² f₁₂₀ |

In all steps the padded Sylvester determinant vanishes at a common *finite* coordinate, including when either source polynomial loses leading degree or vanishes identically. The full integer interpolations use degree bounds from block homogeneity: for π-degrees m,n and upper total (σ,π)-degrees a,b the σ-degree bound is an+bm−mn; the γ-degree is bounded by n·degγ(first)+m·degγ(second). Each sample preserves nominal padding and accounts for drops or the common projective point at infinity. The σ-to-γ interpolation applies the usual same two-block bound. We use no converse of this necessary resultant implication.

## Every embedding of each cubic fails the original ordered tests

Restore the original ordered five tensors in γ,u,v. In ℤ[γ,u] compute each primitive u-axis polynomial Res_v(M,K_A). The four degree pairs are (90,54),(90,54),(90,54),(121,72). For a fixed irreducible f from the above four, specialize the coefficients to the **original** field ℚ[γ]/f. Divide each polynomial exhaustively by u,u−1,u−2 **in this field**, since no such input shift is physical. The first strict polynomial has u-degree 36 in every field; the other three retain their exact degrees and pole multiplicities recorded in [fibres-exact.txt](fibres-exact.txt). Distinct ends were only split for the covering step; the present original simultaneous tests include every ordered pair, even u=v.

At both listed simple finite places of each field, all rational coefficient denominators are units and the first strict polynomial retains degree 36. The four resulting polynomials have gcd 1; the receipt uses the first against a stated linear combination of the others, reduced modulo the first. To see the characteristic-zero consequence, localize the cubic's order with the leading coefficient of f and coefficient denominators inverted at the prime (p,γ−r). The first strict polynomial can be made monic over this local ring. Any putative u is therefore integral, and the finite integral algebra it generates has a prime above the chosen place. Its residual u would be a common finite root, impossible. Equivalently the reduced full-degree first polynomial and coprime combination have a unit resultant. It is **not** necessary to specialize an unrelated extension carrying raw tableau entries or to assume v itself integral. The argument in the abstract cubic field excludes its every embedding, not just a numerical root.

There is also a useful unconditional physical pivot. Write B=8!O₄E₄ and K=8!O₄ diag(λ₁,λ₂)E₄ for the [regular carriers](../sdirk-eight-depth-eight-central-carriers-and-finite-clocks/README.md) with first ordinary column NH on the two true central rows. Each such row has a nonzero individual feed from the unique height-3 stage by its true forward height, so its NH component is nonzero. If (B⁻¹K)₂₁ were zero, the first column of E₄(B⁻¹K)=diag(λ₁,λ₂)E₄ would force both λ₁ and λ₂ to equal (B⁻¹K)₁₁. They are distinct. Hence this spectral slope is a unit on the actual ordinary-orientation chart; no analogous individual rear feed is assumed.

## Reproduce

With python-flint 0.9.0, `python3 -Bu cover.py` rebuilds the entire original projected cover, including the three large integer resultants (~1–2 minutes); `python3 -Bu fibres.py` tests both simple places for all four original fields. `python3 -Bu direct.py` independently reconstructs all original marked tensors from 3,456 physical rooted-word readings, transforms them to symmetric variables by another triangular algorithm, verifies the full reduced covering projections and divided differences at both primes, and separately vetoes each of the eight finite places using the original ordered tensors. The associated output files are [cover-exact.txt](cover-exact.txt), [fibres-exact.txt](fibres-exact.txt), and [direct-literal.txt](direct-literal.txt). `python3 -Bu kernel.py` regenerates the ten finite arithmetic witnesses for byte comparison with the [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightCentralDistinct.lean). `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` compiles it and a separate public consumer on the chosen release. These small stock arithmetic checks do not themselves formalize the original tableau, component coverage or local-ring argument.
