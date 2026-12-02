# All 464 simple base degrees fail the genuine two-fifth square

Use precisely the characteristic-zero hypotheses of the [joint second-clock cover](../sdirk-nine-seven-edge-third-joint-second-clock-cover/README.md): ordinary order nine, strict SDIRK width ≤13, exact active depth seven, ordinary cubic pure rank two, ordinary β=0, ℓ=2, forward singleton k=3. That cover proves the integrality of the true second clock z at every prolongation of either specified place, including for coefficients initially in larger fields. **At each place no physical solution can specialize to any of its 464 simple base degrees.** The degree-three boundary of multiplicity 24 is explicitly *not* covered here. There is no unqualified tableau or 13-stage exclusion in this packet.

## One projective point, not separate roots of several resultants

Use the precise normalized determinant Q for rows (0,1,2,4,5) of the previous cover. Write R(Q) for its simultaneous resultant with the six divided true trilinears. Write T#=T₀+7T₁ and H=T#⁵E₀⁵Λ₂². The eight tangent outputs are the directional derivatives of R at Q in the directions formally denoted
```
H·T₀/T#, H, H·T₁/T#, H·E₁/E₀, H·E₂/E₀, H·Λ₃/Λ₂, H·Λ₀/Λ₂, H·Λ₁/Λ₂ .
```
Each notation means the corresponding **polynomial** homogeneous monomial product (cancel one indicated factor in H), defined on the entire compactification. Their z-degree bounds are the same 2,280: perturbing by one of them respects the coefficient bounds on each T₁ power (the determinant row sum degree nine is ≥5). At any actual common projective point ξ of all seven reduced equations, the resultant as a polynomial in the last form vanishes identically on the hyperplane of forms passing through ξ. Therefore its derivative at Q is proportional to evaluation at ξ, or is the zero covector. The certified H derivative is nonzero on *every* one of the 464 degrees. Thus H(ξ)≠0, all eight directional quotients by that derivative recover that **same** ξ, and no distinct ξ, infinite E, infinite normalized Λ, or T#=0 point can be missed. T₀ is not assumed nonzero. The minimal-valuation rescaling of each true projective tuple before taking residues is valid over every ramified extension; it never insists on the affine Λ coordinates reducing finitely beforehand.

On a regular Fourier section the previous product formula differentiates to R(Q) times the trace of the normalized direction divided by Q in the degree-60 τ algebra. With D monic squarefree, the trace of v is [τ⁵⁹](v D′ mod D), by Lagrange interpolation. For the Y-normalized section matrix the numerator Q has the factor Y⁷ from five E and two signed coefficients. The code computes this factor and all coordinate ratios expressly and only uses a univariate inverse after checking it. Polynomial interpolation on the 4,096-point grid gives the eight full directional polynomials, compared with fresh ordinates. The previous unit-denominator interpolation and generic projective normalization apply to these derivatives as well. Their degrees are 2,275 for the first and 2,276 for the other seven at each place. Independent checking also substitutes every recovered tuple back into all six signed trilinears and all six five-row quartic determinants.

## Finite τ: 404 base degrees, true Gram on precisely two fifths

E has two roots r,s in the integral quadratic splitting algebra. On **each entire residue component** the code verifies the five old gaps, D, sc, U(c), all E(old), the discriminant of E, and the norm of the two individually live R₃ readings at the fourths. The old cardinals and remaining two moment reads determine their actual R₃ and F₃ via μ₃(1),μ₃(h),μ₃(L₃),μ₃(hL₃). All divisions are by local units; a unit quadratic norm includes both fourth orders, even when the algebra splits. No individual output b is assumed nonzero.

For finite τ the norms of S on the fourths and all S(old) are also units. Compute the true R₂ on the seven nonsource early sites as W/S. The source has zero R₂ and the only missing R₂ readings are the two true fifths. For the three features (1,h,F₃), form the model Gram matrix μ₂ on profiles (1,h,L₃) and subtract the seven reconstructed rank-one contributions. The remaining three-by-three matrix must have rank ≤2 regardless of signs, weights or clock collisions. Its determinant is nonzero on all 404 finite degrees in each place. Equivalently its entries m₀,m₁,m₂,n₀,n₁,Q satisfy m₂=(Ym₁−τm₀)/D; no fifth-root or individual fifth-mass normalization is needed.

## τ infinite: the fourth Laurent coefficient, not the naive specialized Gram

Here T₁ is a unit projective coordinate. Put y=T₀/T₁=1/τ, of **strictly positive valuation**, and g_i=D h_i²−Y h_i on each early site. On all 60 infinity degrees, every previously listed earlier-site guard is a unit. Hence hᵢ,F₃,ᵢ,wᵢ=R₃,ᵢ and the cardinal coefficients are integral in any prolongation (adjoin fourth roots of the monic integral E if necessary). Use the original affine continuation Wᵢ(τ), giving
```
R₂,ᵢ = αᵢ + y κᵢ/(1+y gᵢ),       Wᵢ(τ)=ταᵢ+Wᵢ(0),     κᵢ=Wᵢ(0)−αᵢ gᵢ .
```
Each denominator 1+y gᵢ is a unit. The following cancellations hold in the **original field**, not merely on the displayed residue point. The seven-feature affine system for W, for (1,h,h²,h³,F₃,hF₃,F₄), has the scalar right hand sides μ₂((τ+g) times their model profiles), by the [true univariate cardinal system](../sdirk-nine-seven-edge-third-double-fifth-matches-excluded/README.md). Both coefficients of τ follow also by its unique seven-feature solution. Thus α integrates these seven features exactly. The [original monic h⁴ null feature](../sdirk-nine-seven-edge-second-slack-third-source-only-fifth-sum/README.md) has zero evaluations on the seven sites and model μ₂(k)=0. It follows that α integrates h⁴ exactly as well. Comparing constant terms for hʲ, j=0,1,2, now yields **Σκᵢhᵢʲ=0** because g·hʲ has degree ≤4. This is essential; the apparent third-order obstruction vanishes identically.

Write mⱼ,nⱼ,Q for the residual Gram entries at 1,h,… and F=F₃; for example nⱼ=μ₂(hʲL₃)−ΣR₂,ᵢhᵢʲFᵢ. In the original localized power expansion,
```
m₀=O(y³),       m₁=y²M₁+O(y³),        m₂=y²M₂+O(y³),
n₀=yA₀+O(y²),   n₁=yA₁+O(y²),          Q=Q₀+O(y),
Mⱼ=Σκᵢ hᵢʲ gᵢ,   Aⱼ=−Σκᵢ hᵢʲ Fᵢ,       Q₀=μ₂(L₃²)−ΣαᵢFᵢ² .
```
For m₀, the putative quadratic coefficient Σκᵢgᵢ is zero by the three original cancellations. The leading possible determinant after division by y⁴ is therefore
```
−M₁²Q₀ − M₂A₀² + 2M₁A₀A₁.
```
This value is a unit on all 60 infinite degrees. Remainders have an extra factor y with integral coefficients because they come from exact geometric expansion with unit denominators. This argument is valid in non-discrete value groups too: a nonzero leading reduction cannot be cancelled by the positive-valuation remainder. A finite actual τ with negative valuation thus fails; there is no physical literal τ=∞ to add. This is distinct from the finite-τ test, which cannot simply be used at an infinite specialization.

## Reproduction

With python-flint 0.9.0: `python3 -Bu tangent.py` (about 70 s) reproduces the two eight-direction archives; `python3 -Bu fibres.py` reproduces every projective coordinate, original guard check and finite/leading-Laurent residue. `python3 -Bu direct.py` uses the literal eight-row strict matrix in both fourth orientations and the two independent seven-feature W solves. At infinite τ it expands all nine entries through order four, forms the determinant **before** extracting any coefficient, and checks zero through order three and the same nonzero fourth coefficient on every base factor. `kernel.py` and `stock.py LEAN EMPTY_DIR` verify portable nonzero-coefficient arithmetic, not the projective or valued-field theory and not a native HasOrder theorem.
