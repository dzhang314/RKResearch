# At the last two singleton positions the seven non-source third-read sites have distinct clocks

Let an actual ordinary order-nine strict SDIRK tableau over a characteristic-zero field have width ≤13, exact active dependency depth seven, ordinary cubic pure rank two, zero ordinary first-pair parameter β, slack start ℓ=2 and forward singleton height k=5 or 6. Then the seven possible **non-source** stages in the row R₃=bᵀN³ have seven different shifted clocks:
```
u, v, t=2q, z, c=3q, x, a=4q .
```
This is about clock values even when an individual b or R₃ entry is zero. It does not prohibit a collision with the original source shift 0. In particular the genuinely two-free-clock chart (z,x) with no such collision remains open. The result does not decide 13 versus 14.

Use N=A/g−I, h=c_RK/g−1, H=diag h, Fⱼ=Nʲ1, Rⱼ=bᵀNʲ, I=7q and T=I+2=1/g. Let Lⱼ(h)=(J−I_op)ʲ1 at h+1 and μⱼ(P) the mean integral on [0,T] of (J−I_op)ʲP(y−1), where J is the primitive from zero. The [slack support](../sdirk-nine-seven-edge-slack-and-support/README.md) and [source-only head](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md) give u,v=1±√2; the five shifts u,v,t,z,c are distinct, x≠c,a, the original source is the only nonzero quadratic defect, and (Rⱼ)_source=0 for j≤6. The [whole ℓ=2 signed-three exclusion](../sdirk-nine-seven-edge-zero-beta-signed-three-fourth-singleton-excluded/README.md) leaves signed cubic pure rank two, with **no** assumption on its first-pair parameter β′. The actual two reverse-height-one vertices have distinct reflected shifts whose sum is 2 by their true signed two-pivot identities and individually live b. Thus in the original shift their sum is σ=2I−2; their product Z is left entirely unspecified. For k=5 they are both forward-height six. For k=6 they are off-five and on-six. They are called the *last pair* below; no part of the proof needs either individual clock, the product to be nonzero, or β′ to be nonzero.

## The five possible collisions and the exact degree of each head equation

Write U(X)=(X²−2X−1)(X−t)(X−z), λ=μ₇(1)≠0, ν(r,s)=μ₃((X−r)(X−s)L₃). The five distinct R₄ sites give its c reading μ₄(U)/U(c)≠0 by λ=(R₄)_c(F₃)_c. At R₃ the only sites with actual F₃ possibly nonzero have different clocks c,x,a. Their three **individual products** R₃F₃ are the solution of the three moments 1,h,h² times F₃, so at c the product is ν(x,a)/((c−x)(c−a)); at x use ν(c,a)/((x−c)(x−a)), and at a use ν(c,x)/((a−c)(a−x)). In addition (R₃)_a(F₄)_a=λ. Both (R₃)_x and (R₃)_a are nonzero by the true off/on extremal-path sums. No non-extremal entry is assumed live.

The basic field is K=ℚ(q) with the previously [proved irreducible degree-eight diagonal](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md). The fixed shift a differs from u,v,t,c (unit at both places below). If x is one of u,v,t,z, the scalar R₃ test with U(X)(X−a) kills all sites except c. If z=a use the different scalar test U(X)(X−x), also leaving only c. Their undivided equations are respectively
```
λ(c−x) μ₃(U(X)(X−a)) − μ₄(U)ν(x,a) = 0 ;
λ(c−a) μ₃(U(X)(X−x)) − μ₄(U)ν(x,a) = 0  (z=a).
```
These tests remain valid if *both* types of coincidence hold. In cases x=u,v,t, the first expression is linear in z; at x=z it is at most quadratic; at fixed z=a the second is linear in x, all over K(u). At each place the exact respective degree is 1,1,1,2,1 and every root is simple and listed. At all roots the seven entries have **exactly one** duplicate, with c never a member. Thus double collisions are disallowed by the actual marked equations and distinct residue values, not deleted before specialization. This exhausts every possible collision in the displayed seven sites.

## Unpooling the original individual split mass with a true square

Let p be the later member of the duplicate: the off-third x if x is an earlier clock, or the on-fourth a if z=a. Let l be its equal-clock mate among the first four non-source stages. The genuine m=(R₃)_p is nonzero; do not equate it with (R₃)_l. The scalar moments at R₃, after subtracting its known c reading above, give all five distinct clock sums by interpolation in degree ≤4. Thus all individual R₃ entries except this pair are known, and (R₃)_l is its known pooled sum minus m. The true F₃ and F₄ at l are zero. At p they equal fixed values f/m and d/m by the actual R₃ products. At the other five sites both F₃,F₄ are known: F₃ vanishes below third height, and F₄ vanishes below fourth.

The two new R₂ entries lie at off-four y and on-five e=5q for both k=5 and k=6. They are at distinct clocks and have nonzero extremal readings in their actual graph. Take the eight features
```
Φ=(1,h,h²,h³,h⁴,F₃,hF₃,F₄)
```
with model replacing Fⱼ by Lⱼ. At the seven previously indexed sites i set Dᵢ=(R₂)ᵢ(hᵢ−y)(hᵢ−e). The eight exact moments of (H−y)(H−e)Φ imply
```
Σᵢ Φᵢ Dᵢ + y μ₂((X−e)Φ_model) = μ₂(X(X−e)Φ_model).
```
Use the variables D_p/m and D_l+D_p instead of D_p,D_l. Their columns are m(Φ_p−Φ_l) and Φ_l respectively, independent of m. The resulting 8×8 matrix in seven modified readings and y has unit determinant in **every** complete fibre. This gives y in the original marked head field and independently verifies y,e avoid all seven old shifts, including at the duplicated pair, in every reduction. In particular the initial equation did not divide by either gap. Recover the separate R₂ entries by dividing their proved gaps. Now (R₂)_p=w m for known w, while (R₂)_l+(R₂)_p and all other known weights are fixed. The R₂ residuals on 1,h determine both new tail weights at y,e by their two-site Vandermonde; these weights and the residuals on F₃,hF₃,F₄,hF₄ do not depend on m, since (R₂)_pFⱼ,p is fixed and Fⱼ,l=0. The two actual new weights specialize to units. This fixes both new F₃,F₄ readings.

The ordinary grade-eight test R₂(F₃⊙F₃)=μ₂(L₃²) is now **A−B/m=0** with B=w f²: the p contribution is B/m, the l contribution zero, and every other term is constant. Both A and B are units in every marked original fibre by the checks. Thus m=B/A, not an assumed integral stage entry, and all nine non-source known R₂/R₃ and F₃/F₄ values specialize integrally.

## Leaving the last pair uncalibrated: denominator and infinity control

Put Q_Z(X)=X²−σX+Z. On an actual solution the two last sites annul Q_Z. For each of the nine known non-source sites hᵢ let Dᵢ(Z)=Q_Z(hᵢ); the duplicate sites remain two **separate** columns. Take the nine true tests hʲ (0≤j≤5) and hʲF₃ (0≤j≤2), with their ordinary models. Their 9×9 evaluation matrix has unit determinant in all twelve marked donor-order fibres at each place, even at the repeated early clock. Let nᵢ(Z) be the affine readings obtained by this inverse on μ₁(Q_Z times each model). At every physical solution nᵢ=Dᵢ(R₁)_i. The nine nᵢ(hᵢ(σ−hᵢ)) are all units at both places on every fibre, which forbids every last-pair collision there in the **original field**. No denominator involving the source appears since its R₁ entry is independently zero, even if a last clock equals zero. Only now use the rational weights wᵢ=nᵢ/Dᵢ.

There is also a division-free second path to the nᵢ. In the true signed model with M=Nᵀ, H′=diag(I−h), seed b, d′=M²b−L₂(H′)b, one has Mb=H′b, H′d′=β′Md′ and 2M(H′²b)=M²(H′b)+H′M(H′b). Eliminating Md′ yields the literal row identity
```
2 Q_Z(hᵢ)(R₁)_i = ((4+β′)(I−hᵢ)−4β′)(R₂)_i − 3β′(R₃)_i,
β′=1+I(2−I)+Z.
```
The coefficient uses exactly the product of the two **reflected** first shifts, plus one. It requires no normalization by any bᵢ, β′, or h′ᵢ. On the two complete modular fibres the program additionally verifies coefficient-by-coefficient that these affine polynomials satisfy all nine cardinal identities for the auxiliary Z; the original-field infinity proof below uses the defining nine-cardinal inverse, so it needs no passage from those modular identities to a symbolic identity in Z.

Write mⱼ=μ₁(Xʲ)−Σᵢ wᵢhᵢʲ and lⱼ=μ₁(XʲL₃)−ΣᵢwᵢhᵢʲF₃,ᵢ. Define the two residual 3×3 forms with rows (1,h,F₃) and columns (1,h,F₃) or (1,h,hF₃) by applying μ₁ on the formal-products model and subtracting the nine known individual weighted products. On any physical solution they are each supported on just the two last stages and both determinants vanish. The genuine F₃² and hF₃² tests cost 1+6 and 1+7, respectively. Each individual site contributes one rank-one matrix, so each determinant times U_Z=∏ᵢDᵢ(Z) is a polynomial of degree ≤9: the determinant is multiaffine in all nine individual wᵢ **even when two denominators are identical**. No possible common residue root at a denominator was cancelled.

For the first cleared determinant the sharper bound is ≤4 **over the original field**. Every rational residual used is bounded at infinity. The nine cardinal identities give mⱼ₊₂−σmⱼ₊₁+Zmⱼ=0 for 0≤j≤5 and its l analogue for 0≤j≤2. Descending gives m₀,m₁=O(Z⁻³), m₂=O(Z⁻²), l₀=O(Z⁻²), l₁=O(Z⁻¹). With S the bounded F₃² residual, its determinant (m₀m₂−m₁²)S−m₂l₀²+2m₁l₀l₁−m₀l₁² is O(Z⁻⁵). Multiplication by the degree-nine monic U_Z proves the bound. At each reduction this first polynomial has degree exactly four. Thus the original leading coefficient is a unit; any original Z is algebraic and integral at every extended place under consideration. Its residue must annul the two undivided cleared polynomials. The second does not need a characteristic-zero improved degree bound, because the first has already ensured integrality. The two reduction polynomials have degree 4 and an explicit Bézout sum of one on each fibre, contradicting any finite root, including the residue of an originally legal Z where some Dᵢ becomes zero.

## Transfer and reproducing the checks

Each of 191 (q=138) and 233 (q=35) gives a **separate** proof over characteristic zero. Start with the abstract irreducible K and lift the selected simple q-root (degree eight, integral coefficients and unit leading coefficient) into ℤₚ. The donor polynomial is monic, with two distinct residue roots; either embedding of its possibly split extension is covered. For each of the five cases the original polynomial's proved degree upper bound and its matching unit leading reduction make every root algebraic and integral; all its roots reduce to the enumerated degree count, including both roots for x=z. Extend this place to each relevant original algebraic head extension. Linear algebra and its unit checks then make every reconstructed reading, y and m an integral element of that very extension. No individual tableau weight or tap outside those reconstructed quantities is assumed p-integral; none must be reduced to apply the square, which fixes m *before* its specialization. Finally the bound at infinity and the two resultants above cover the last product in every algebraic extension. An ambient characteristic-zero field with transcendental tableau coefficients causes no change: the constrained parameters are algebraic by these original equations. In case order x=u, x=v, x=t, x=z (twice), z=a, the two independent last resultant lists are
```
191: 18, 1, 97, 126, 61, 178
233: 139, 227, 131, 128, 49, 113 .
```

* `python3 -Bu certify.py` (python-flint 0.9) rebuilds the full marked field reductions, pooled and normalized individual systems, exact square calibration, the signed recurrence against all nine cardinal matches, corrected 3×3 forms and twelve polynomial Bézout certificates. No intermediate field data file.
* `python3 -Bu direct.py` (stdlib) uses literal primitive iteration, ordinal strict prefix taps in both donor orders, an annulling row and unmodified physical R₂ weights, and the unsimplified individual square at trial splits and its forced value. It uses **no signed recurrence** for the final three-site forms: nine ordinary cardinal tests and eleven fresh grid values give two polynomials and literal 8×8 Sylvesters. Each Python replay runs in under one second on the reference machine.
* `python3 -Bu kernel.py` checks the regenerated [portable stock receipts](../../lean/RKCert/ReviewedNative/SDIRK9EarlyClockCollision.lean); `python3 -Bu stock.py LEAN EMPTY_DIR` compiles them and a separate public consumer. These are the twelve finite Bézout identities, not an end-to-end native tableau proof.
