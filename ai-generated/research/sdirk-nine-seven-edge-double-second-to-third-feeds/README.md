# Every third-height reading is live and the two-by-two strict block is invertible

In characteristic zero take a strict SDIRK tableau of ordinary order nine, width at most thirteen, and exact active dependency depth seven. Choose one of its two actual readings:

* On the ordinary side take S=A/γ−I, v=1, H=diag(c/γ−1) and the incoming height f. Assume the ordinary cubic pure dimension t=2.
* On the signed side take S=(A/γ−I)ᵀ, v=b, H=diag((1−c)/γ−1) and the outgoing-to-live height r. Assume the signed cubic pure dimension t′=2. All b are the original individual output weights.

Suppose heights one and two in this reading are both double. Then **every individual height-three row i has (S³v)ᵢ≠0. If the third height is double, the literal 2×2 strict block from the second to the third height has nonzero determinant.** In particular the signed conclusion gives each actual (bᵀN³)ᵢ≠0 at outgoing height three. Neither the second nor the third initial signed weight is required to be nonzero. Clocks can coincide across heights.

## Why two moments suffice

Write h for the diagonal of H, Fⱼ=Sʲv and Yᵢ=F₂,ᵢ. The [physical height profile](../sdirk-nine-width-thirteen-seven-edge-profile/README.md) gives a single source and two **distinct** h-values within each double height. By the [signed/ordinary rank and true evaluation proof](../sdirk-nine-seven-edge-third-singleton-opposite-rank/README.md#why-a-four-hop-commutator-detects-the-opposite-rank), through the second height, S v=H v, the first pair u,v₁ have distinct nonzero shifts and nonzero seed entries, and
`2 S H² v = S² H v + H S H v`. That proof through height two uses only that those first two heights are double, not that height three is a singleton. On each second site j it gives 2(S H²v)ⱼ=hⱼYⱼ, since S²Hv vanishes there. If Yⱼ=0, the two first-height tap contributions solve the homogeneous Vandermonde with nonzero determinant u v₁ (v₁−u) v_u v_{v₁}. Both taps would vanish, contradicting the existence of an incoming two-hop path. Thus for the two second sites x,y we know YₓY_y(y−x)≠0 in both physical orientations.

We need a second moment of the same two taps at each third row. The genuine word

    G = (S² H−2 S H S+H S²) S v

is pure of grade four: in the scalar primitive model [J,[J,X]]=0 by [X,J]=J², and shifting either letter by the identity does not change the commutator. It vanishes on the complete five sites through height two because each summand has three strict steps. On those sites v,Hv,H²v,F₂ are independent: the first three entries give the nonzero weighted first-clock Vandermonde and any second Y supplies the fourth pivot. This proves that evaluation on these five coordinates is injective on the four-dimensional E₂. By [bilateral saturation](../sdirk-nine-width-thirteen-bilateral-pure-ranks/README.md#the-actual-signed-and-ordinary-spaces) the actual reading-side K₄ equals R E₂. Here R=HS−SH−(I+S)² has diagonal −1 and is triangular in the chosen orientation. The five sites form a predecessor-closed subset in that orientation, so its restriction to these five coordinates is an invertible triangular map. Evaluation of K₄ is consequently injective there as well. Thus G=0 at **all** sites; we did not assume that a signed coordinatewise product is a rooted word.

At any actual height-three site i, all three-hop contributions start at height zero and traverse each next height. In S² H S v the penultimate height-two component is (S H²v)ⱼ=hⱼYⱼ/2. Hence the two literal equations are

    F₃,ᵢ = SᵢₓYₓ + SᵢyY_y,
    (2/3)hᵢF₃,ᵢ = x SᵢₓYₓ + y SᵢyY_y.

If F₃,ᵢ=0, the distinct second shifts force both weighted tap contributions to vanish, and the nonzero individual Y's force both actual taps zero. This contradicts height three. If there are two third sites a,b₀, form M from their two rows of S on donors x,y. Applying the two original equations simultaneously gives the **cleared** identity

    3(y−x)YₓY_y det(M) = 2(h_b₀−h_a) F₃,a F₃,b₀ ≠ 0.

This uses the distinctness of the two physical shift values within height three; it divides no signed seed and does not assume every entry of M is nonzero. In the signed orientation M is a transpose of an original physical coefficient block.

## A separate all-on corollary

Suppose the ordinary and signed cubic pure ranks are both two, the ordinary singleton is k=3 and the reverse singleton is k′=4. Then k+k′=7 gives f+r=7 for every row by the height-profile theorem (a stage's being an ancestor alone would not suffice). Hence the ordinary fourths are the two reverse thirds and the ordinary fifths are the two reverse seconds. The preceding signed theorem makes each R₃,ᵢ=(bᵀN³)ᵢ nonzero at the two ordinary fourths and makes the **original fourth-to-fifth 2×2 strict block** invertible. Each fourth has nonzero immediate feed from the unique third c, so also F₄,ᵢ=Nᵢc F₃,c≠0. On these two sites the true tall weights R₃,ᵢF₄,ᵢ are nonzero and have normalized first moment 4q where 1/γ=7q+2. Their shifts differ; neither equals 4q. Likewise each second lies on a longest path, necessarily through c, so its immediate tap to c is nonzero. Its R₅ reading equals R₄,c times that tap; its F₂ is nonzero by the earlier proof. The marked tall mean 2q on this true pair then excludes 2q as either second shift. None of these weights is identified with an individual b. These additional consequences use all-on coverage, unlike the two orientations of the main theorem.

## Controls and scope

`certify.py` checks the two Cramer expansions and the full determinant as formal integer polynomials. `direct.py` independently multiplies literal strict matrices in both orientations, including a zero second and zero third signed seed, common cross-height clocks and nonzero two-way feeds. They obey the source and through-third rank-two equations but are not represented as order-nine methods. `kernel.py` compares the three portable formal coefficient expansions with the checked-in module, and `stock.py LEAN EMPTY_DIRECTORY` freshly compiles and audits its public declarations. The actual RK implication is a source proof; no unrestricted order-nine stage bound changes.
