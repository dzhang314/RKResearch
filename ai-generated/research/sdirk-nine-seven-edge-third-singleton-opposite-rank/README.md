# A third singleton forces cubic rank two on the opposite side

Over a characteristic-zero field let an ordinary order-nine strict SDIRK tableau have width at most thirteen and exact active dependency depth seven. Let k and k′ be the unique interior singleton heights of its true incoming and outgoing-to-live height profiles, and t,t′ its ordinary and signed cubic pure ranks.

* **If k=3, then t′=2 and dim K₅=7.**
* **If k′=3, then t=2 and dim K′₅=7.**

No restrictions on β, β′, cross-height coincidences, slack start or individual output-weight signs/support. The second assertion is a proof with the actual signed seed, not a reflection of an ordinary coordinatewise square. Neither implies a change of stage-count interval. In the all-on k=ℓ=3 chart, k′=4, the first assertion rules out the signed-rank-three case; it does not rule out both ranks two or ordinary rank three.

## Why a four-hop commutator detects the opposite rank

We will find a genuine grade-five pure vector that vanishes on all six sites through the singleton, while six vectors in the Volterra image are independently detected there. The opposite cubic flag annihilates these seven directions, so it can have dimension at most six.

Use the [physical eight-level profile](../sdirk-nine-width-thirteen-seven-edge-profile/README.md) and the [bilateral flag and rank proof](../sdirk-nine-width-thirteen-bilateral-pure-ranks/README.md). There are thirteen active stages, only the specified interior height is single, all other interior heights contain two **different** clocks, and λ=w S⁷v≠0. In the ordinary reading put S=N=A/γ−I, H=diag(c/γ−1), v=1 and w=bᵀ. In the signed reading S=Nᵀ, H=diag((1−c)/γ−1), v=b and w=1ᵀ. In either case let Fⱼ=Sʲv, Rⱼ=w Sʲ, T=1/γ=7q+2; use the true corresponding incoming height a. In forward orientation a=f; in signed orientation a=r is the longest original path to a nonzero b. Every strict contributing edge raises the chosen height. Fⱼ is zero at a<j, even if b has other nonzero entries. Rⱼ is zero at a>7−j: forward this follows by concatenating an incoming path to the indicated nonzero-output suffix; in reverse a nonzero terminal-1 path means at least j original incoming hops, and f+r≤7. These are support statements, not assumptions about nonzero individual coefficients.

The [paid one-mark formula](../sdirk-nine-width-thirteen-seven-edge-profile/README.md) gives singleton shift h_c=3q and R₅ H F₂=2qλ. For the signed reading the reverse mark at slot 2 is I−h, I=7q, at ordinary slot 5, hence it is (7q−5q)λ. Likewise the reverse third singleton has shift 7q−4q=3q. The finite scalar calculation in this packet also checks the original one-mark identities modulo the tall eighth word, not a quadrature extrapolation.

Suppose first that the rank on the reading side is two. Through height one the source s has shift 0 and the two first donors have distinct shifts u,v₁ and live initial entries. Each first donor has only s as strict predecessor. Forward its nonzero tap equals its own shift. **Signed:** the unique height-zero original sink is individually live; D(1) gives Sb=Hb. On either first row i this reads Sᵢₛ bₛ=hᵢ bᵢ≠0, hence both hᵢ and bᵢ are nonzero. Higher starting signed entries are not divided. The rank-two parameter-free identities, in these normalized coordinates on each respective reading, give S v=H v and
```
2 S H²v = S² H v + H S H v .
```
For the signed formula see the [literal signed initial-height proof](../sdirk-nine-seven-edge-signed-first-two-singletons-excluded/README.md); it uses the two signed cubic identities, not a signed rooted product.

On either height-two row i let Yᵢ=F₂,ᵢ=(S H v)ᵢ and Zᵢ=(S H²v)ᵢ. S²Hv vanishes there since every two-hop prefix begins at the unique source where Hv=0. Thus 2Zᵢ=hᵢYᵢ. If Yᵢ vanished, the two first-donor taps would solve the homogeneous system with determinant u v₁(v₁−u) v_u v_{v₁}≠0. Both would vanish, contradicting height two. This applies **individually to both rows**, even with zero signed initial weight or zero physical shift at height two.

There is just one height-three site c. By the support intersection λ=R₄,c F₃,c, with both factors nonzero. The six ordinary or signed grade≤3 columns
```
v, Hv, H²v, F₂, HF₂, F₃
```
are independent upon restriction to the source, the two first, the two second and c. Their block-triangular evaluation determinant is the product of the initial weighted Vandermonde, YₓY_y(y−x), and F₃,c. Only distinctness *within* the first and second pairs is needed. Grade-three dimension on the present rank-two side is six.

The normalized Volterra operator R=H S−S H−(I+S)² has triangular diagonal −1. The six-site height subset is strictly predecessor-closed for this S, so restriction of R E₃ also has rank six. (On the signed side use R′ E′₃.) This six-dimensional space is contained in the grade-five pure space. Consider the additional grade-five **word**, not a pointwise product,
```
G=(S²H−2SHS+HS²) S² v .
```
In the scalar model [J,[J,H]]=0 since [J,H]=−J². Four strict hops make G zero through height three. For a height-four i, every contributing four-hop term must start at height zero, go through a height-two j, then the singleton c. Both actual height-four rows have nonzero Sᵢc, since their individual maximum height is four. Moreover R₅,j=R₄,c S_cj on each height-two j. Thus the **true** R₄/R₅ identities above yield
```
Σ_j S_cj hⱼ Yⱼ=(R₅ H F₂)/R₄,c=2q F₃,c,
Gᵢ = Sᵢc [ (hᵢ−2h_c)F₃,c + Σ_j S_cj hⱼYⱼ ]
   = Sᵢc F₃,c (hᵢ−4q).
```
This did not require either, or both, second donors to feed c. The two height-four shifts differ; at least one of these evaluations is nonzero. Hence G is outside the preceding six-dimensional Volterra image and the reading-side fifth pure dimension is at least seven.

Finally K₅ annihilates E′₃ (or K′₅ annihilates E₃) by the paid complementary grades 5+3=8. The opposite flag has dimension 4 plus its cubic pure dimension, which is at least two; in ambient dimension thirteen, the fifth pure dimension is exactly seven and the opposite cubic pure dimension is two. If instead the reading-side cubic pure dimension was three, the bilateral inequality t+t′≤5 **already** forces opposite rank two. The invertible R sends the seven-dimensional E₃ into K₅, so the same exact fifth dimension follows. This last case is a dimension argument; no first-two-row rank-two identity was assumed for a rank-three side.

## Reproduction

The standard-library exact `certify.py` computes the four needed mark polynomials with rational iterated primitives. `direct.py` multiplies the actual strict path matrices, with both height-two inputs feeding the singleton and with zero and nonzero later signed seed entries; it tests the triangular determinant, individual product calibration, and fourth contrast in both orientations. These are nonvacuous local controls, not order-nine methods. `kernel.py` reproduces the module-first portable scalar coefficient receipts and `stock.py LEAN EMPTY_DIR` checks fresh public imports. The physical rank theorem is source-level.
