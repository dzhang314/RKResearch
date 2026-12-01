# A true depth-eight central double cannot have a clean first defect

Let a characteristic-zero ordinary RK tableau of order ≥8 have at most ten lower triangular stages and common nonzero diagonal γ. Suppose the active graph has strict depth eight and its unique doubled **true forward height is 4**. For its actual ordinary initial ratio u=(c₁−γ)/γ, **β=1+2u−u² is nonzero**. Equivalently the first nonsource row cannot have zero quadratic defect. The [physical count through seven](../sdirk-eight-seven-zero-char-zero/README.md#combined-physical-count) and [separate count-eight theorem](../sdirk-eight-eight-zero-char-zero/README.md) then imply that every original quadratic defect is nonzero on this central layout. No relation between the two end ratios or raw individual weights is assumed. This is separate from [equal end ratios](../sdirk-eight-depth-eight-central-equal-end-ratios-impossible/README.md), permits initially unknown weight support, and does not exclude the remaining all-dirty central chart, other depth-eight layouts, or width ten.

## The original source-only and number-field reductions

Number stages by grouping forward heights as (0,1,2,3,4a,4b,5,6,7,8), using numeric array positions 0,…,9. This is a valid topological ordering even when one central twin can be interleaved later in a literal input tableau. The strict matrix is N=A−γI and C=diag(c). By [saturated first heights](../sdirk-eight-saturated-first-two-heights/README.md) there are exactly ten active original stages, the first shift is γu≠0, and the local first defect is γ²β/2. If β=0 then the available physical counts force δ=Ac−c²/2=(γ²/2)e₀. Indeed at least one defect vanishes and the source itself is nonzero. The ordinary zeroth defect moment gives b₀=0. No other individual weight is assumed live at this point. In particular **δ² is proportional to δ and supplies no new test here**.

Use the [true two-sided bicubic reduction](../sdirk-eight-depth-eight-central-strict-pair-cubic/README.md); its original coefficient polynomial C₄₂(γ,u) is required even at every exceptional ratio or rank. Work in the actual abstract quadratic field F=ℚ[U]/(U²−2U−1), covering either signed real root. Substituting U in C₄₂ gives an original γ-polynomial of degree **42** with nonzero constant. Its coefficients are determined by integral remainders modulo the monic quadratic. At each of the following simple U-places the leading coefficient and constant of that actual polynomial are units. The table lists its **entire**, squarefree reduction; it does not search only the prime field.
| p | U residue | degrees of all γ factors | opposite-ratio equation | degrees of the two physical middle clocks over each γ component |
|---|---:|---|---|---|
| 1031 | 559 | 42, irreducible | monic linear common gcd | 1,1 |
| 1009 | 571 | 1; 41 | monic linear common gcd on each | 2; 1,1 |

On each γ component the original no-mark W(NNN) has degree exactly three in the opposite ratio v. Its gcd with the two-singleton companion K₀₂ is the indicated linear polynomial, without assuming v≠u. Both arise from the [original ordinary/signed heads](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md). The true central D=W(INN), fourth clocks a=W(CNN)/D and y=W(NNC)/D, and generalized-pencil determinants are units wherever divided. Its true monic quadratic is separable, with both roots included as the table indicates. The ordinary first-column spectral slope is a unit at every component. All six individual ordinary prefix rows (counting both central stages) are reconstructed; the tail clocks at positions 6,7,8,9 are y, 1−γ(1+2v), 1−γ(1+v), 1−γ. Every pair of the **nine nonsource clocks** differs by a valuation unit at the relevant place.

## Recover the genuine ordinary source-column taps

Write h=c−γ1, Y=Nh, d₀=γ²/2. Except at the source,
```
Y_i = h_i²/2−γ h_i−d₀,       2N(h²) = N Y+h·Y .
```
The first is exactly δ_i=0; the second is the separate global grade-three identity. The head shifts are 0,t,2t with t=γu, and the height-2 tap from height 1 is s=2t(3u−2)/(4u), from the actual singleton formulas at β=0. For the height-3 row, the row sum, the given Y_i and the second identity give a square three-equation linear system on its three possible strict taps. All determinants used below are units at each complete place.

For a central row with actual clock λ there are four possible earlier taps n_j from the four singleton heights. It cannot receive a tap from the other same-height stage. Define its true ordinary head H_i=2(3u−2)(h_i−t)h_i−8uY_i. With S=B⁻¹K the [regular clock matrix](../sdirk-eight-depth-eight-central-carriers-and-finite-clocks/README.md), let ρ=(λ−S₁₁)/S₂₁. Then
```
 (λ−a)H_i = ρ n₃ H₃
```
is the actual fourth equation. It is the ordinary left-eigenvector ratio since (NH)_i=n₃H₃. The source variable H₃ and the actual row-solving pivots are nonzero units on both central-root choices. The resulting n_i=N_i0 for positions i=1,…,5 are forced from those four singleton rows and the two individual middle rows. At a split middle polynomial use both roots; at an irreducible quadratic adjoin one and use the conjugate for the other. An alternative ordering interchanges the two physical labels and leaves the final test unchanged.

## A genuinely new square after computing the nine actual weights

The vector Nδ is an ordinary zero-profile feature of grade three. Its pairing with Cʲ through j≤4 is paid at ordinary order eight. Since δ=(γ²/2)e₀ with γ≠0, write ω_i=b_i N_i0. Thus
```
  Σᵢ ω_i c_iʲ = 0       (j=0,1,2,3,4).
```
Let P₄(X)=∏_{k=6}⁹(X−c_k), the product over the four original tail clocks. One linear combination gives Σ_{i=1}⁵ b_i N_i0 P₄(c_i)=0. Add this to the eight ordinary scalar quadratures Σ_{i=1}⁹ b_i c_iʲ=1/(j+1), j=0,…,7. The resulting nine-by-nine system is invertible at each whole place and uniquely recovers **all nine individual nonsource weights**. All nine values are valuation units. In particular dividing by these weights below is justified only *after* this calculation, not inferred from nine clean defects.

The first five ω_i are fixed; the four equations with j=0,…,3 recover the four remaining ω_i from the unit four-tail Vandermonde. The degree-four moment is checked too. Since each tail b_i is a unit, this fixes all N_i0. The pointwise square (Nδ)² is an ordinary zero-profile feature of grade six. Its true output must be zero, hence
```
   S = Σ_{i=1}⁹ ω_i N_i0 = Σ_{i=1}⁹ b_i (N_i0)² = 0 .
```
This is the square of the **strictly propagated** quadratic defect, not the ineffective δ² test, and uses original, not reflected, weights. Instead its entire finite-field remainder is nonzero on every component. In the power bases of [places.json](places.json) the respective remainders have (degree, constant coefficient) (41,846) at the first place and (0,934),(40,341) at the second. These are field identities, not sign estimates or evidence from sampled real points. As a check on the order source, 2A(c²)=A²c+C Ac and Ac=c²/2+δ imply 3A(c²)=c³+2Aδ+2Cδ. Thus in this branch bᵀ(Ac²)²−1/63=γ⁴S/9 by ordinary quadrature, the cubic strict-defect moment and b₀=0.

## Why the exhaustive reductions exclude every characteristic-zero point

Localize the integral quadratic order at either listed simple U root modulo p. Because the first γ-leading coefficient is a unit, the actual γ is integral over this local ring and its prime extends by lying over; the γ residue is one of the listed complete irreducible factors. The nonzero constant also keeps γ a unit. The degree-three leading coefficient of W(NNN) is then a unit, so the actual v is likewise integral and its residue is forced by the full common gcd. With nonvanishing D and det B, the monic characteristic equation makes both actual central clocks integral. Extend the place to them; its squarefree reduction forces either ordering of the two different roots. Both are reconstructed together. All subsequent claims of integrality proceed through the verified unit denominators of the original prefix systems, 9-weight system, 4-tail system and individual tail weights. No arbitrary unnormalized tableau coefficients are presumed integral. A characteristic-zero solution in any extension of either embedding of F would have to specialize its actual S=0 to the computed nonzero remainder. Each complete place supplies a contradiction independently.

## Replays

With python-flint 0.9.0, `python3 -Bu certify.py` gives [full-exact.txt](full-exact.txt). `python3 -Bu direct.py` independently reconstructs the opposite shift and both middle clocks from literal rooted words, uses rows of K−(other clock)B and Cramer's rule on the original matrices, and recovers the same individual weights by nine-node cardinal interpolation and the same tail products by four-node cardinals. Its [separate output](direct-literal.txt) covers all three finite components. `python3 -Bu kernel.py` compares the complete [stock Init source](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightCentralCleanSource.lean) to the field data; `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the module and an outside import. Its 27 source-product identities and three nonzero reduced square sums use no-carry base 10⁹ (at most ten products, degree ≤42, coefficients <1031). The source proof, not these portable arithmetic leaves alone, establishes the physical and specialization implications.
