# At depth seven, doubling the first two interior heights is impossible

In a lower triangular tableau over any characteristic-zero field, of ordinary order ≥8, at most ten stages and common nonzero diagonal g, suppose the exact active dependency depth is seven. The configuration of doubled true forward heights **{1,2} is impossible**. Consequently the [three remaining placements](../sdirk-eight-depth-seven-no-singleton-first/README.md) reduce to **{1,5} and {1,6}**. These two placements, other depths, and the unrestricted real stage interval 10–11 are not settled here.

The [detected-square gate](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md) and [nonzero-β exclusion](../sdirk-eight-depth-seven-double-one-two-forced-donors/README.md) leave only the original Bd=0, β=0 case on {1,2}. Use normalized h=(c−g1)/g, n=(A−gI)/g, δ=(Ac−c²/2)/g². The two donor shifts a,b are the distinct roots of P(X)=X²−2X−1, not assumed globally ordered. The two distinct true height-2 shifts are called s,t. Five late singleton stages L at heights 3–7 have the [already reconstructed signed reverse prefix](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md) in K=ℚ[g]/(d42); this uses the rising fixed complementary labels, not an assertion that all such labels are true reverse heights. Every one of the five late original weights is nonzero, from the five separately checked diagonal pivots in that prefix, before any local normalization. We carry those five stages in reverse order. Their exact reflected clocks are c′ᵢ, actual normalized shifts hᵢ=(1−c′ᵢ)/g−1, and the signed strict matrix on them divided locally by their own weights is known. No early-stage b normalization is assumed.

## The source is the only nonzero physical defect, including a repeated g

The true forward cubic gives hδ=β nδ=0. Thus all rows at nonzero normalized shifts are clean. The two donors have nonzero shifts; the five known hᵢ are nonzero in K; at most one of the two true distinct height-2 shifts can be zero. At the source δ=1/2. If one of those two height-2 stages repeats g, let its defect be w. It has Y=(n²1)ᵢ≠0 by the two-donor Vandermonde, so w−1/2=Y≠0. On the source, both donors and the *other* height-2 stage, E₂=span(1,h,h²,n²1) has full rank four: the first three numerical labels are distinct and the last one's Y is nonzero. This four-row set is closed under all predecessors; there is no same-height edge. Hence the invertible lower triangular R=CA−AC−A² makes F₄=R E₂ inject on the same four rows. But δ²−δ/2 is a true F₄ vector (not a signed square), zero except possibly at the offending g-clock, where its value is w(w−1/2). It must be zero, giving w=0. Thus in all cases 2δ=e₀, the physical source coordinate, and Bd=0 gives b₀=0. Every true signed row of grade ≤5 annihilates e₀ by ordinary order. No literal size of a pooled weight or a denominator at s=0 or t=0 was used.

## A unique signed grade-three row fixes the sum s+t

Take the six true signed reverse features z, C′z, (C′)²z, (C′)³z, d′, M d′. Here z=b is unnormalized, M=Nᵀ, C′=I−C, and d′=(gI+M)C′z−(C′)²z/2. Their values divided by the weights on the five late stages only are computed from the actual reverse prefix. Its first five columns have nonzero determinant in K. A unique combination R₃ with coefficient 1 on M d′ vanishes on those five stages. Its scalar density in the original variable y is ρ(1−y), where ρ is the cubic contributed by its four scalar powers; the two defect profiles are zero. Write Iρ(f)=∫₀¹ρ(1−y)f(y)dy, h(y)=y/g−1. R₃ annihilates the source, as just proved. Multiplying by P(h) kills both donor sites. Consequently the true R₃ P(h) row seen by clock moments is supported only at the two height-2 shifts; no individual nonzero R₃ weights there need be postulated. The original field gives
```
Iρ(P)=0,       Iρ(hP)≠0,     S=Iρ(h²P)/Iρ(hP).
```
The grade ≤7 annihilation of P(h)(h−s)(h−t) therefore forces s+t=S, including any allowed g-clock. S is a reduced degree-41 field element of checksum 5f3e02f3939f46df68e0f1edb6090942effd5e3b5ae2df0a2e50ddd3b3a605e9. This neither determines their product prematurely nor requires a chosen square root of 2.

## Recover five affine products, not five potentially singular ratios

Let T=st remain arbitrary in the actual extension, and put U_T(h)=P(h)(h²−S h+T). This vanishes on every nonsource early stage. For each of the five signed features z,…,d′ above, its source coordinate is zero. Its actual reading on U_T is therefore the sum over the five late stages of its normalized prefix values times
```
mᵢ(T)=bᵢ Uᵢ(T),                   Uᵢ(T)=U_T(hᵢ).
```
The grade is at most 3+4=7. The first four target reads are ∫₀¹(1−y)ʲ U_T(h(y))dy, 0≤j≤3; the fifth is zero from the true signed d′. The fixed nonsingular five-column prefix hence fixes each mᵢ as an affine polynomial in T in the original number field. In particular mᵢ=bᵢUᵢ is a necessary *product* identity: a collision Uᵢ=mᵢ=0 is not excluded or divided out. The known quantities νᵢ=bᵢ(n³1)ᵢ on all five are obtained by dividing the previous five entries of the reflected 8!·1ᵀ M³ row times z by 8!g³. This is an actual transposition (1ᵀ(Nᵀ)³=(N³1)ᵀ), not equality of original output weights or of unrelated terminal reads. The computed five νᵢ are individually nonzero.

## Two genuinely nonlinear readings

On the whole original tableau 2n²1=P(h)+e₀, from the physical defect expression. The parameter-free cubic 2n(h²)=n³1+h·n²1 gives
```
n e₀ = ℓ(h) + e₀ + (3/2)n³1,      ℓ(h)=h+(1−h/4)P(h).
```
Indeed apply n to e₀=2n²1−P(h), then substitute the cubic; h·e₀=0. The continuous profile of n e₀ is zero, since e₀=2δ is a genuine grade-two zero-profile feature. Therefore its true ordinary coordinate square and its h-multiple have zero ordinary read, at grades 6 and 7. Since (n³1) is zero through height 2, and b₀=0, expanding these two reads gives
```
Aₖ + 9 Σᵢ νᵢ² hᵢᵏ/bᵢ = 0  (k=0,1);
Aₖ = 4∫₀¹ h(y)ᵏ ℓ(h(y))² dy + 12 Σᵢ νᵢ hᵢᵏ ℓ(hᵢ).
```
Only the five previously proved live bᵢ occur in these denominators. The ordinary polynomial term has degree ≤7. Multiply by ∏mⱼ(T), then use mᵢ(T)/bᵢ=Uᵢ(T); this is legal even if mᵢ=Uᵢ=0. The following two original polynomials in K[T] must **both** vanish:
```
Fₖ(T)=Aₖ∏ⱼmⱼ(T)+9Σᵢ hᵢᵏνᵢ² Uᵢ(T) ∏_(j≠i)mⱼ(T).
```
They have degree at most five term by term. No affine common factor, platform pivot in T, unknown distinct clock or leading coefficient was canceled.

## Characteristic-zero conclusion and independent controls

At p=97, g=35 is a simple full-degree-place root of the original irreducible d42 (the reduced polynomial retains degree 42). Inverting its rational leading coefficient and selecting this simple residual root gives a place of K. The exact reduced field representatives used in the final coefficient formulas all have denominator prime to 97, as checked coefficientwise. Both degree-five polynomials retain their full original degree at this place. Their reductions in ascending order and the two full Bézout multipliers are:
```
F₀=(10,9,49,1,88,72)       A=(26,47,15,31,22)
F₁=(35,93,0,90,71,87)      B=(12,45,66,36,42)
A F₀+B F₁=1 mod 97.
```
Hence the nominal 5-by-5-degree Sylvester resultant in K has nonzero reduction: no finite common root exists over any extension of K. The proof specializes the *original coefficient pair*, not an unknown physical T or putative tableau. The two older places (101,17),(103,3) leave a degree-one common factor after reduction and are explicitly not proof places. Every case of the fixed-source β=0 chart is excluded, completing the {1,2} exclusion with its two predecessors.

* `python3 -Bu certify.py` (python-flint 0.9.0) computes the genuine signed combination, integrals, five affine mᵢ, five νᵢ and both quintics in K before taking the good-place Bézout unit. It compares the [complete control](proof-place.json) byte-for-byte.
* `python3 -Bu direct.py` (stdlib) independently searches literal seven-slot cut words at p=97, recovers all five signed-prefix stages and their taps, and constructs the signed cubic boundary row. At six distinct product values it solves a separate 35-by-35 linear system on the literal original block: five early weights, five late weights and 25 individually weighted crossing taps bᵢnᵢⱼ. A word on a triangular two-block matrix crosses at most once; its coefficients are given by its early and late-only evaluations plus one outer product at each strict letter. Actual early n-rows use the two donor Vandermonde, not the affine-product formula. Both squared source-tap reads are evaluated directly on these data, including all 25 possible crossings, and multiplied by their recovered ∏m. Six values reconstruct the full degree-≤5 coefficients, agreeing with both original reductions. The finite test systems are not asserted to be actual tableaux.
* `python3 -Bu kernel.py` verifies transport into the [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthSevenDoubleOneTwoImpossible.lean); it checks all 97 values of both padded affine-product formulas and the full unit coefficient identity. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks that file and a distinct public import. The source-level graph/order/number-field proof above is not claimed as a fully native HasOrder theorem.
