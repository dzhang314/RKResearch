# Saturation and weighted cubic transport at the second slack start

This is an input to the sixth-singleton proof, but its flag conclusion holds on **every** order-nine strict width-≤13 exact-depth-seven profile with ℓ=2, not just at k=6. Use the ordinary Eⱼ,Kⱼ and reflected E′ⱼ,K′ⱼ of the [bilateral flag theorem](../sdirk-nine-width-thirteen-bilateral-pure-ranks/README.md) and the actual B=diag(b); no bᵢ is divided. On the whole second-slack profile
```
dim K′₃=2,   dim K₅=7,   dim E₅=11,
K₅⊥=E′₃,   E₅⊥=K′₃,   B E₃⊆E′₃,   B K₃⊆K′₃ .
```
Pairings here are unweighted after B has been applied.

If the ordinary cubic pure rank t is three, the signed one is two by the bilateral theorem. The invertible Volterra commutator R embeds E₃ (dimension seven) into K₅; the six-dimensional E′₃ annihilates K₅. Thus dim K₅=7, without any further height or degree assumption. For t=2, the complete nonzero β sector at ℓ=2 is already excluded by the [regular third and fourth cuts](../sdirk-nine-seven-edge-second-slack-regular-fifth-secant-excluded/README.md), leaving β=0 and k=3,…,6. The [complete signed-three dispatch](../sdirk-nine-seven-edge-zero-beta-signed-three-fourth-singleton-excluded/README.md) requires t′=2 in these surviving cases. Thus 6≤dim K₅≤7 from RE₃ and E′₃⊥.

It is important that the lower alternative is impossible without *assuming* t′=3. Here is the dependency in the original proofs, rather than a converse of the published signed-rank statement.

* At k=3 the [original third-singleton proof](../sdirk-nine-seven-edge-second-slack-third-singleton-excluded/README.md) already identifies a seventh direction even at t′=2: a nonzero fourth-hop commutator vanishes on the six-row prefix detecting RE₃.
* If k≥4 and dim K₅=6, necessarily K₅=RE₃. The [cubic-head source](../sdirk-nine-seven-edge-zero-beta-signed-three-cubic-heads/README.md) uses the equality and only that equality from signed rank three. Specifically the first six restricted E₃ rows form a basis, the first five are independent, and triangular R preserves these two ranks on the predecessor-closed subsets. Thus all three grade-five pure columns A,B and the fitted cardinal column vanishing through the first five lie in one line. This gives x=q+2z−2 and the same irreducible original z-cubic. Its remaining weighted equations are actual ordinary R₃ and R₄ moments, using no signed cubic dimension.
* At k=5,6 the [forced-fifth exclusion](../sdirk-nine-seven-edge-zero-beta-signed-three-fifth-on-excluded/README.md) on that head uses only actual forward taps, their R₂ cardinals and the actual ordinary F₃² test. At k=4, the [free-fifth product](../sdirk-nine-seven-edge-zero-beta-signed-three-free-fifth-product/README.md) uses the same head and purely ordinary weighted tests. The [last fibre proof](../sdirk-nine-seven-edge-zero-beta-signed-three-fourth-singleton-excluded/README.md) additionally uses K₅=RE₃ on the same six injective rows to reconstruct the two true fifth tap rows; all following cardinal and square tests are ordinary. Hence those exclusions hold under the putative K₅=RE₃, not only under its former sufficient hypothesis t′=3. This rules out dim K₅=6 without reversing any implication.

Now four scalar clock columns have independent images modulo K₅ by the rational complementary Hilbert pairing. Thus dim E₅≥7+4=11. The two-dimensional K′₃ annihilates E₅, so equality holds; similarly the six-dimensional E′₃ annihilates K₅. For v∈E₃ and w∈K₅, the ordinary rooted product v⊙w has grade ≤8 and zero scalar profile, so ⟨Bv,w⟩=0. Likewise if v∈K₃ and w∈E₅. These give the two claimed inclusions. The argument uses no signed pointwise square and applies to individually silent rows.

Under the zero-β ordinary-rank-two assumptions, put d=F₂−L₂(h); Hd=0. The physical parameter-free cubic identity gives 4Nd=3(F₃−L₃(h))−(h−4)d (coordinatewise). Thus B(F₃−L₃)∈K′₃, also directly because F₃−L₃ is a true cubic pure column. For signed t′=2 with D(1), write M=Nᵀ, H′=diag(I−h), d′=M²b−L₂(H′)b. The true sink and first signed donor give independent evaluations on d′,Md′: at the live sink d′=b_sink/2 and Md′=0; at that donor (Md′)ᵢ=h′ᵢ bᵢ/2≠0 by its sole possible strict successor, the live sink. Their span is K′₃. When β′≠0 the signed cubic H′d′=β′Md′ therefore yields actual scalars α,η with
```
bᵢ(F₃,ᵢ−L₃(hᵢ)) = (α+ηh′ᵢ)d′ᵢ
```
at every row, without dividing an individual bᵢ or d′ᵢ. For β′=0 only the basis d′,Md′ is claimed. At k=6 the reverse first shifts are q and 2−q, so β′=1+q(2−q)≠0 by the original degree-eight diagonal. The main proof uses exactly this last, appropriately guarded affine form.
