# At most one early silent clock can coincide with an occupied ordinary site

Work in the characteristic-zero strict ten-stage order-eight SDIRK chart with its sole nonzero quadratic defect at ordinarily silent first, cubic individually undetected, and all five ordinary weights at physical 6,7,8,9,10 on distinct sites. **At most one of the individually distinct silent clocks at 2,3,4,5 can be an ordinary site.** The [two initial clocks](../sdirk-eight-undetected-last-five-no-initial-ordinary-clock-match/README.md) are already absent. This packet excludes the possibility that both the silent fourth and fifth clocks occur among the ordinary five. It does not exclude a single coincidence, absence of coincidences, or the unrestricted width ten.

Write normalized head clocks A,B,s,y, with s the fourth and y the fifth. The [four nonzero amplitudes and the genuine reverse-weight relation](../sdirk-eight-undetected-last-five-four-distinct-silent-amplitudes/README.md#exhaustion-and-the-surviving-signed-relation) imply that Ω(e)/h_e is interpolated by a quadratic T on these four silent sites. Ω is the monic ordinary nodal quintic. If s,y both match, T is a multiple of (X−s)(X−y). Comparing its values at A,B and canceling only their nonzero gaps with s,y gives

    h_B ∏_{unmarked ordinary r}(A−r) = h_A ∏_{unmarked ordinary r}(B−r),

where the three unmarked ordinary sites are the complement of s,y. No division by a silent/ordinary gap at a putative marked site is used. One may instead use physical coordinates gA,gB and physical ordinary clocks, since both sides acquire the same factor g³.

## Seven masks and the original physical finite projection

Put g=γ≠0, x=1−g, and let w be the physical ninth gap. The labeled ordinary terminal triple T₈,T₉,T₁₀ is x−d,x−w,x where d=2g−w (reverse star) or d=2w (reverse arithmetic). Let N be the monic mask of these three sites and mⱼ=I(XʲN) for j=0,…,4, I(Xⁱ)=1/(i+1). With D=m₀m₂−m₁², b=m₁m₂−m₀m₃ and c=m₁m₃−m₂², put H=Dm₄+b m₃+c m₂ and U(X)=D X²+bX+c. H=0 and the actual two remaining ordinary sites are exactly the roots of U; D is the product of their two nonzero masked masses and squared gap. In particular D≠0 physically, with no sign assumption.

The complement mask V is one of the following, using a=gA,b₀=gB:
* All three terminal sites unmarked: V=h_B N(a)−h_A N(b₀).
* Only terminal i is unmarked (both missing roots are unmarked): V=h_B(a−Tᵢ)U(a)−h_A(b₀−Tᵢ)U(b₀).
* Exactly terminals i,j are unmarked: put p=h_B(a−Tᵢ)(a−Tⱼ), q=h_A(b₀−Tᵢ)(b₀−Tⱼ); a missing root Z must satisfy (pa−q b₀)+(q−p)Z=0. V=D(pa−q b₀)²−b(pa−q b₀)(q−p)+c(q−p)² is its fixed quadratic-linear resultant, also necessary if the linear slope vanishes.

These are 1+3+3 masks, not an assumption about the chronological order of the two roots of U or the two matches. Both orders are retained below. This proof does not use the separate fourth-at-sixth/terminal exclusion; the latter supplies only shared code importing original coordinates.

## Why the fixed factor can be divided over the original field

Use T=g+ℓw, ℓ=3 for proof and 5 for control. After g=T−ℓw the original H has w-grade nine and a nonzero **constant** leading coefficient, divided out once. Let H be the resulting monic polynomial and K=gD. For each mask set P(T,Z)=Res_w(H,V+Z Kᵐ), a polynomial of Z-degree at most nine. Use m=2, except m=4 for front star/rear arithmetic when exactly terminals {8,9} or {8,10} are unmarked. A quadratic power in those two cases can leave a spurious higher-order intersection at a zero-K point; it is not simply dropped.

The source evaluates the original resultant in Q(v)[T] at all ten values Z=0,…,9, each with its tensor coefficients reduced via 2v²=1. C(T) is the monic gcd over **Q[T]** of the two rational-coordinate polynomials of every one of those values. Therefore C divides the entire P coefficientwise: inverse interpolation over these distinct rational values uses only nonzero rational constants. The quotient A(T)=P(T,0)/C(T) is checked by exact multiply-back. C need not be the entire content over Q(v).

**Necessary-root lemma.** If H(T₀,w₀)=V(T₀,w₀)=0 and K(T₀,w₀)≠0, then A(T₀)=0 even when another w projects to the same T₀. P(T,0) is a nonzero checked univariate polynomial, so T₀ is algebraic. In an algebraic closure of the local T−T₀-adic function field, each root W of monic H is integral; its residue roots give all roots of H(T₀,w), with multiplicities. By the norm factorization, the generic order of P(T,Z) in the Gauss valuation with Z of order zero and transcendental residue is the sum of min(ord V(T,W), m·ord K(T,W)). There is no cancellation at equal order because the residue of Z is transcendental. At Z=0 each summand is instead ord V(T,W), never smaller. For any branch reducing to the physical w₀ the first order is zero and the second positive, since K is a unit at that point. Thus ord P(T,0)>ord C, as required. This is an original characteristic-zero saturation argument; no specialized gcd, simple common-root assumption or cross-gap cancellation is substituted for it.

Listed in complement mask order all, {8}, {9}, {10}, {8,9}, {8,10}, {9,10}, the exact retained T-degrees are:

| front / rear | retained degrees |
|:--|:--|
| star / star | 22, 39, 39, 36, 62, 60, 60 |
| star / arithmetic | 20, 34, 39, 36, 58, 54, 60 |
| arithmetic / star | 24, 39, 39, 36, 66, 60, 60 |
| arithmetic / arithmetic | 22, 37, 39, 36, 62, 56, 60 |

## All finite descendants, including repeated projections

Both embeddings of v at 20353 and 28921 retain each original T-degree and leading coefficient as a unit. Therefore an actual T is integral over a valuation above each place. All roots of the reduced A, including nonsimple ones, are covered by its squarefree **support**, never assumed simple in characteristic zero. At each support factor monic H keeps degree nine, so the physical w is integral; its original V specializes and every factor of the common w polynomial is taken. The full common polynomial is coprime to the **actual** gD at every such component. Thus the missing quadratic can now be made monic at each place, and both missing ordinary clocks are integral. We enumerate both chronological choices 6,7, all applicable complement mask roots, and both assignments of the two marked ordinary sites to physical silent stages 4 and 5. A mismatched complement is rejected only by its nonzero original linear mask value.

For a surviving assignment let z=c₆/g. The [true fifth and sixth affine laws](../sdirk-eight-undetected-last-five-no-initial-ordinary-clock-match/README.md#original-fourthfifthsixth-equations-before-specialization) for the same unknown physical interpolation slope ρ are F₀+ρF₁=0, P_A+ρE=0, P_τ+ρG=0. On every matching residue at least one of F₁P_A−F₀E and F₁P_τ−F₀G is nonzero. These are original polynomial cross-products, so a hypothetical ρ itself need not be integral and no slope is canceled. This is the full exclusion. A secondary check uses the individually weighted ninth/tenth cardinal: its cleared determinant is affine in ρ. Its cross with at least one of the other three laws is also nonzero on most, **not all**, finite placements; all exceptions are printed and still fail the independent fifth/sixth test. No equal bᵢ or unsigned averaging is used.

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0. The independent control uses a different tilt 5, distinct primes 38833 and 39503, both embeddings and all 28 mask/law sections. It reconstructs the true six affine coefficients from strict fourth/fifth/sixth tap trials on four free fourth values with two extra holdouts, separately checks fifth affine interpolation on a held-out fifth at each trial, all three physical monic-quintic orthogonality moments and the direct two-missing-root recurrence, and computes the terminal determinant again with the two separate physical integrated cardinals. The true tested sites need not themselves support any canceled cross-gap. The [stock module](../../lean/RKCert/ReviewedNative/SDIRK8UndetectedLastFiveAtMostOneSilentOrdinaryMatch.lean) exports 112 coefficient-bounded Bézout certificates for all proof-place scalar supports and their nonzero descendant witnesses. Check by `python stock.py LEAN EMPTY_DIRECTORY`. The original resultant-content proof and the RK reductions are mathematical/executable rather than end-to-end Lean theorems.
