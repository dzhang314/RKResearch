# A third ordinary singleton cannot have the source defect repeated at height two

Let a strict SDIRK tableau over a characteristic-zero field have ordinary order nine, width at most thirteen and exact active dependency depth seven. Assume its ordinary cubic pure dimension is two, its ordinary singleton is at height k=3, and its first-pair parameter β is nonzero. **The common second-height defect δ cannot equal the ordinary source defect 1/2.** There is no assumption on the signed rank, slack start, signs, or support of the individual output weights. This excludes one genuine part of the remaining all-on k=3 case; it does not decide the rest of it or the unrestricted stage count.

## First goal: reduce the third physical row to one value of β in the original degree-eight field

Write N=A/γ−I, h=N1, H=diag(h), Fⱼ=Nʲ1, Rⱼ=bᵀNʲ. The true singleton shift is c=3q, with T=1/γ=7q+2; the [eight-height graph and moment proof](../sdirk-nine-width-thirteen-seven-edge-profile/README.md) gives R₄,c F₃,c≠0. Its [shifted irreducible degree-eight diagonal polynomial](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md#exact-first-slack-prefix-and-a-genuine-square) defines K=ℚ(q). Use d=(I+N)(1+h)−(1+h)²/2, e=2d, p(X)=(1+2X−X²)/2, B=β. The two first shifts u,v are distinct nonzero roots of H₁=X²−2X+B−1, with e=B at both, e=1 at the source. Both second F₂ values Y=d−p(h) are nonzero, whether these stages are longest-path vertices or not. The [ordinary square calibration](../sdirk-nine-seven-edge-third-regular-second-defects/README.md) gives d²−p(H)d=2δ N²d globally. We now assume 2δ=1, so e=1 at both seconds. Their shifts are the two different roots of X²−6X+4+4/B: the undivided original second-height relation is
`B C₃(h)+(2δ)[(4+B)h−4B]=0`, with C₃=X³−6X²+3X+4. At 2δ=1 it has the additional factor h, but h=0 is impossible here since d=p(0) would kill the true Y. We did not take a pole in the earlier calibration.

We need the **actual fourth tall column at the third row**, not an arbitrary quartic fit. Put

    L₄=(X⁴−12X³+30X²+4X−15)/24,
    a=5/4−(5B+12)X/(6B)+(B+4)X²/(12B).

Then F₄−L₄(h)−a(H)d is fourth-grade pure (L₄ is the scalar model of F₄). It vanishes on the source and both first stages: L₄(0)+a(0)/2=0, and 24(L₄+aB/2)=(X²−10X+15)H₁. In the basis d,Hd,H²d,N²d of K₄, only the last direction can do this. At either second site, Y=F₂≠0 and (N²d)ᵢ=Y/2. For D=2δ the literal identity

    B[24(L₄+a D/2)+18(D/2−p)] = (X−6)[B C₃+D((4+B)X−4B)]

therefore fixes this last coefficient to 3/2. On our D=1 chart N²d=d²−p(H)d, and F₄ vanishes on the genuine third row by height. Writing E=e_c, we have the full equation

    3E²+[4a(c)−6p(c)]E+8L₄(c)=0.                       (1)

Let μ(F)=R₄F(h) for scalar polynomials F of degree at most four; these are the original paid normalized primitive moments. Denote μⱼ=μ(Xʲ), α=μ₂−2μ₁−μ₀(c²−2c), and ℓ=μ(H₁)=μ₂−2μ₁+(B−1)μ₀. Original Euclid in K proves μ₀α≠0. R₄ is supported on the source, first and second pairs, and c. Consequently the genuine scalar and squared moments of (e−1)H₁ and (e−1)(e−B) give

    (E−1)R₄,c H₁(c)=−ℓ,
    (E−1)(E−B)R₄,c=B μ₀≠0.                             (2)

In particular E differs from both 1 and B. If H₁(c)=0 then ℓ=0, while ℓ−μ₀H₁(c)=α≠0; conversely ℓ=0 is impossible by the first equation and the second. Thus the original B_c=1+2c−c² is physically forbidden, and eliminating only the live products gives E=Bα/ℓ. No assumption on coincidence of c with a second clock was made.

Insert this actual E into (1) and clear B and ℓ. Its full polynomial in B has degree exactly two over K (the apparent B-denominator in a cancels the B of E). The exact leading coefficient is a unit, the already forbidden B−B_c divides in K[B] itself, and the other factor is linear with distinct root B_* in K. `certify.py` computes all three coefficients, exact linear division, and the full reduced degree-seven representative of B_*. This is not a modular factor discarded because it looks like a pole. In particular every actual first and second pair and its E are algebraic over the original K.

## Second goal: check the true fourth and fifth two-site planes for that remaining value

We recall the [physical two-site equations](../sdirk-nine-seven-edge-second-slack-regular-fifth-secant-excluded/README.md#first-moments-on-two-genuinely-distinct-fourth-height-sites). Their transfer uses only k=3 (hence double fourths and fifths) and the six now-reconstructed rows; none of that packet's second-slack calibration is reused. Let φ=(1,h,h²,e). On the six known sites the degree-three basis is 1,h,h²,h³,e,he. If Lⱼ is cardinal on them and Tⱼ=R₃(φ Lⱼ), then Tⱼ minus the actual scalar R₃,ⱼφⱼ belongs to the two-plane of the fourth sites; R₃ is supported through height four. Every scalar moment of a pure e product is zero by ordinary order, including the true products used at the fifth step. For P=φ₄ₐ∧φ₄ᵦ this gives det(φⱼ,Tⱼ,P)=0 and the ordinary Klein quadratic in its six Plücker coordinates. The two distinct fourth h-values imply P≠0.

Either of the following finite places covers **every** original embedding, by identifying the purported K with ℚ[q]/D. Hensel lifts the indicated simple D-root to ℤₚ. B_* is integral there by its exact printed rational coefficients (all denominators inverted by the replay); B, ℓ, the initial discriminants and the actual E denominators reduce to units. Extend this place to the algebraic coordinates selected by a purported solution. The first two monic quadratics have distinct roots in the residue field, so their unordered true roots reduce to both displayed roots, never to two copies of one. The replay checks all four orderings of the two pairs.

| p | q | B_* | first shifts | second shifts | third (h,e) | fourth pencil directions |
|---:|---:|---:|---|---|---|---|
|103|11|5|11,94|16,93|33,60|18,77|
|331|17|30|37,296|10,327|51,140|95,262|

The six-site cardinal inverse has unit determinant at each place. Four original equations of the fourth wedge system have a unit minor on the first four coordinates, hence in the original valuation ring these coordinates are linear homogeneous functions of (P₁₃,P₂₃). Both parameters cannot vanish. Substitution into the Klein quadratic has a unit leading coefficient at (1,0); P₂₃=0 is impossible in the original field, and τ=P₁₃/P₂₃ is algebraic and integral. Thus only the two displayed distinct residues are possible. This argument does **not** assume that the complete original six-row system has rank four. One may first work with its four certified rows over the algebraic extension generated by the known six sites; subsequent shapes solve monic equations there. No valuation on unconstrained original b or later taps is needed.

On each direction P₀₁ is a unit after P₂₃=1. The two fourth clocks are the two roots of X²−(P₀₂/P₀₁)X+P₁₂/P₀₁, and the corresponding e-values equal (P₀₃X−P₁₃)/P₀₁. Thus both are integral without dividing a clock difference. In every direction the true quadratic reduces to two different roots; both orders are checked. At p=103 the fourth clock pairs are {27,68} and {23,38}; at p=331 they are {32,277} and {265,329}. The original eight-site fourth-grade cardinal inverse has unit determinant in all lifts.

Now use R₂ (supported through height five) and the eight previously reconstructed φ-columns to form the analogous necessary fifth wedge equations, using the eight cardinal functions of weighted grade ≤4. In addition take the **actual** residual e² minus its eight-site polynomial interpolant. Its image under R₂ after multiplication by φ must belong to the fifth two-plane. This uses at most 2+4+2=8 grades, within ordinary order nine; it does not identify individual weights with the R₂ readings. In all four fibres an explicit inverse six-by-six minor of the augmented linear system forces the entire fifth bivector zero. The distinct h-values at that fifth height prove it is nonzero. These unit minors contradict the original equations; no fifth clocks or unknown weights were specialized.

## Reproduction and formalization scope

`python3 -Bu certify.py`, `fibres.py`, `direct.py`, and `kernel.py` reproduce the four frozen outputs (all under a second with python-flint 0.9). The independent standard-library direct computation uses the original third-coordinate evaluation at every residue B, solves for the literal six R₄ weights and the third defect by Cramer, enumerates the fourth planes in a different affine chart, and vetoes the fifth by three independent quotient rows rather than the primary six-dimensional minor. `stock.py LEAN EMPTY_DIRECTORY` builds the portable certificate and a fresh public consumer. Its six arithmetic receipts cover the complete two direction quadratics and four inverse minors. The physical reduction and extension-of-place argument are source proofs, not an end-to-end native HasOrder theorem.
