# A genuinely affine reverse numerator cannot share its Gauss root with a quartic amplitude numerator

Work over a characteristic-zero field at the ten-stage strict SDIRK order-eight floor. The only nonzero quadratic defect is the physical first, and the nine nonfirst clocks are pairwise distinct. Take the [actual nine-site numerators](../sdirk-eight-silent-one-nine-site-pade/README.md), either with nine individually active nonfirst ordinary weights, or with eight and one additional silent, reverse-live stage. If T has degree one and S has degree at most four, S is a nonzero multiple of the fourth shifted Legendre polynomial. **T and S are coprime.** In the eight-active layout this proof uses actual b₈≠0; for b₈=0 the stated corollary uses the [separate lower-degree quartic exclusion](../sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth/README.md). No claim here excludes a coprime affine T, a quintic S, a quadratic T, repeated nonfirst clocks, or the unrestricted ten-stage case. The real interval remains 10–11.

## Force the mark and distinguish it from a canceled cubic

Let `L=70ℓ₄=1−20X+90X²−140X³+70X⁴`, let W(U)=I[(U(X)−U(Y))/(X−Y)], and use monic D of degree nine. In the corrected identity, with R=W(D)+δ and constants absorbed in a nonzero affine P, we have
```
L R − D W(L) = P T²,        R(cᵢ)=D′(cᵢ)bᵢ,  T(cᵢ)=D′(cᵢ)wᵢ.
```
If β is a common root, W(L)(β)≠0 by the original rational gcd. Thus D(β)=0: the marked Gauss root is an actual physical nonfirst site. Since T(β)=0, its w is zero and it cannot be the allowed reverse-live extra silent stage. It has nonzero b. The actual identity bᵢhᵢ=wᵢP₁(cᵢ) therefore forces **h(β)=0**. Differentiating the corrected scalar identity at β instead gives its individual weight **b(β)=W(L)(β)/L′(β)**, the ordinary Gauss weight (positive over an ordered field). This derivation does not compare two original tableau weights or set δ to zero.

At the other eight sites the normalized actual cubic reading is proportional to C(X)=L(X)/(X−β), taking C under a common scale. The cubic extension at β would be proportional to L′(β)≠0; it is **not** the physical reading at the mark. Since the h readings a,b at the [literal front](../sdirk-eight-clean-front-universal-fifth-clock/README.md) are both nonzero, β is not gA or gB. The terminal ratio is nonzero and the penultimate ratio uses k≠0 by the distinct-nine-site argument; β cannot be x=c₁₀ or c=c₉. It remains to consider its placements 4,5,6,7,8.

## All finite front and rear sections

Write g=γ≠0; the star and arithmetic heads, A,B,m,a,b,H₄(s) and `2v²=1` are as in the [physical fifth theorem](../sdirk-eight-clean-front-universal-fifth-clock/README.md). The literal equations force the degree-at-most-three diagonal
```
b C(gA) − a C(gB)=0 .
```
In every residue component below this has full degree three, g,C(gA),C(gB),gA−β,gB−β are units. Hence use h₀(X)=a C(X)/C(gA) for the normalized unmarked reading, not at the mark.

* If four is the mark, its actual H₄(β/g) must vanish. It is a unit on every section.
* Otherwise h₀(gs)−H₄(s) is a cubic with genuine original factors (s−A)(s−B) by the true literal calibration. The two fourth gaps are physically nonzero; the remaining linear has unit lead and gives s. It differs from A,B at the proof places. At a marked fifth, the [universal fifth polynomial](../sdirk-eight-clean-front-universal-fifth-clock/README.md) actually vanishes at y=β/g on **all** proof sections. Do not exclude the hole using that clock test. Give it its real required reading H=0 instead, solve all three strict predecessor tap moments at A,B,s, and evaluate the determinant of [h,Yh,Ac³−c⁴/4,Ah] on physical 2,3,4,5. This determinant must vanish by the rank-three flag. Its value is a unit throughout.
* If physical eight is the mark, the ratio w₈/b₈ must be zero. The [actual reverse triple](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#the-rear-fixes-the-diagonal-before-the-literal-head-is-used) has u=(x−c)/g, x=1−g, c=x−gu, k=1+2u−u²≠0. The three wᵢ/bᵢ ratios divided by the terminal one are 1,k,k on the star and 1,k,−kJ/H on the arithmetic geometry, where H=−2+u+4u²−u³, J=2+3u−12u²+4u³, H≠0. In a star the mark is impossible. In arithmetic its clock d=x−2gu=β fixes u and requires J=0; direct evaluation gives a unit. The rear reduction here assumes only individual nonzero weights of 8,9,10, with no equality among them.

Only a mark at 6 or 7 remains. All three rear readings now equal their cubic h₀. The actual affine multiplier gives collinearity for h₀ divided by the three ratios. At star the original cleared collinearity, after division by u(u−1)(u−2), is
```
−2 h₀(x) − g² h₀″(x) + (2/3)g³ h₀‴(x).
```
The three removed values are genuine physical collisions. This remaining constant in u is a unit on every diagonal. At arithmetic the original cleared expression is `H h₀(x−2gu)+2J h₀(x−gu)−kJ h₀(x)`. After exact division by u² it has degree at most **three**, not four: [certify.py](certify.py) verifies this for an arbitrary cubic over the original symbolic ring. Its leading coefficient is a unit at both split proof places, and the residual cubic is squarefree there. No root is removed from this cubic.

## Use the two missing sites without dividing by a Gauss contact

For a retained arithmetic gap let d=x−2gu and G₆(X) be the monic product at gA,gB,gs,x,c,d. The remaining three physical sites are the fifth gy, the mark β, and one unknown z (the other one of six/seven). With ρ(X)=k(X−c)h₀(x)+(x−X)h₀(c), the actual P is proportional to ρ by its physically calibrated values at x,c. These cannot both vanish because P≠0 and x≠c. At each of the **three other** Gauss sites ξ the original nodal equation is
```
G₆(ξ) W(L)(ξ) (ξ−gy)(ξ−z) = λ ρ(ξ)(ξ−β)
```
for a common scalar (after one nonzero ξ−β is canceled). Set Vξ=G₆(ξ)W(L)(ξ)(ξ−gy). The three-by-three determinant with rows [Vξ,ρ(ξ)(ξ−β),ξVξ] must vanish. We do not divide by Vξ or assume any additional site avoids a Gauss root. This determinant is at most quadratic in y. Throughout the full diagonal/gap tower, its padded 2×2-degree resultant with the true universal fifth polynomial is nonzero; the latter has its full degree two. No y survives, including any specialization at which the other quadratic could lose degree.

## Characteristic-zero transfer and independent control

At 30119 and 30137 the true 2v²−1 and L have two and four simple roots. All are included. Work locally at a prime over the chosen rational prime: by monicity after dividing by the units 2 and 70, v and β are integral. The original diagonal has degree ≤3 and retains a unit cubic lead for every residue pair, so every possible g is integral. All its irreducible residue factors, not only linear ones, are processed. The unit guards above make the fourth linear monic, the arithmetic gap cubic monic, and the actual fifth polynomial monic successively. The gap factors of relative degree d are processed in the full degree-d extension of each diagonal field; every conjugate of each factor is included. A physical characteristic-zero solution therefore specializes to a retained finite section. In that section the original resultant is a unit, giving a contradiction. No numerical root isolation, sign assumption, or unproved lifting from a fiber census is involved. There are 144 weighted (v,β,head,g,u) tuples per place: 2·4·2·3·3.

Run `python -Bu certify.py`, `python -Bu direct.py`, and `python -Bu stock.py LEAN EMPTY_DIRECTORY` with python-flint 0.9.0 and SymPy, retaining the sibling clean-front polynomial receipt and the common [small-certificate helper](../sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth/receipt.py). The independent direct reconstruction at 15233 and 15289 never uses the universal fifth polynomial: it substitutes the unmarked cubic into the *literal* four-row rank, recovers a linear fifth after the three true cuts, and solves three Gauss equations for the monic missing pair. The unique actual regular fifth is never a root of that pair on any section. The [portable Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineReverseMarkedGaussQuartic.lean) checks 32 packed cubic-diagonal Bézout receipts. The tableau derivation and extensions/resultants are source mathematics, not presented as a full Lean theorem.
