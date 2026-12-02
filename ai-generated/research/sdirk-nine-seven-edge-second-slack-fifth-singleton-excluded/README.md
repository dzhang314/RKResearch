# The ordinary-rank-two second-slack fifth singleton is impossible, including zero signed parameter

In characteristic zero no ordinary order-nine strict SDIRK tableau of width ≤13 and exact active dependency depth seven has ordinary cubic pure rank two, reverse singleton k′=5 (ℓ=2), and forward singleton k=5. No individual support, diagonal sign or additional clock-distinctness hypothesis. The [previous regular-parameter result](../sdirk-nine-seven-edge-second-slack-regular-fourth-on-excluded/README.md) handles β≠0; this excludes the remaining β=0 sector. It is independent of the neighboring [sixth singleton's fixed terminal pair](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/README.md): here the last pair's product is *free* and its signed parameter may be zero. Other singleton indices, ordinary rank three, longer graphs and global 13 versus 14 are outside the conclusion.

## Common original inputs, not the sixth singleton hypothesis

Use the original seven non-source R₃=bᵀN³ clocks u,v=1±√2, t=2q,z, c=3q,x, a=4q. They are all different by the [early-collision theorem](../sdirk-nine-seven-edge-zero-beta-last-singletons-early-collisions-excluded/README.md), which separately covers k=5,6. Here N=A/g−Id, h=c_RK/g−1, I=7q, T=I+2=1/g, Fⱼ=Nʲ1 and Lⱼ the formal profile of Fⱼ. As at k=6, the source is the only dirty row and has zero R₀,…,R₆; R₂ additionally sees off-four y and on-five e=5q. At k=5, of the two possible R₁-only sites **both** now have true forward height six, and their two reflected clocks sum to 2 by signed cubic rank two. Their individual original physical clocks, with sum σ=2I−2, are not fixed; write Z for the free product and B=1+I(2−I)+Z for the signed first-pair parameter.

The [weighted-transport source](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/transport.md) gives dim K₅=7, dim E₅=11 and B_w K₃⊆K′₃, where B_w=diag(b) is the ordinary individual weight matrix. In particular with h′=I−h, d′=M²b−L₂(H′)b, M=Nᵀ and G_i=F₃,i−L₃(hᵢ),
```
bᵢ Gᵢ = α d′ᵢ + η (Md′)ᵢ .
```
This statement uses the two genuinely independent d′,Md′ vectors, not an unproved affine multiple of d′ when B=0. The ordinary grade profile, not a signed square, pays the transport.

For the first five physical sites h=u,v,t,z,c, use the [original homogeneous first-row calibration](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/README.md#2-five-actual-rows-give-a-matrix-pencil-in-x). It applies unchanged: the R₃ and R₂ supports, first seven clocks, on-five e and the E₄ prefix detection at m=5 are identical for k=5 and 6. In particular y=Y/D with D≠0, Y,D affine in z and independent of x. We restate the minimum data here. Write U(X)=(X−u)(X−v)(X−t)(X−z), λ=μ₇(1), sc=μ₄(U)/λ, ν(r,s)=μ₃((X−r)(X−s)L₃); sc≠0 and ν(c,a)≠0 are original guards. Set S(X)=(DX−Y)(X−e), ρ=μ₂(SL₄)/λ, Δ_h=S(h). For each of those five sites the reference gives a nonzero early scalar g_h and polynomials A_h,W_h, each affine in x:
```
A_h = g_h(h−x) (R₃)_h,        W_h = g_h(h−x) Δ_h (R₂)_h .
```
At h=c one has F₃,c=U(c)/sc; at u,v,t,z, F₃=0. No late gap, including Δ_h, is assumed nonzero. The finite scalar expressions constructing these W,A (not just their names) are in the linked derivation and reproduced in pencil.py.

**Sixth row at the marked on-fourth stage.** Take g_a=U(a)(c−a), nonzero by the seven-site result. The scalar test (X−x)U(X) at R₃ kills every site except c,a. With (R₃)_c=sc ν(x,a)/(U(c)(c−x)(c−a)) it gives
```
A_a=(c−a) μ₃((X−x)U)−sc ν(x,a)  =  g_a(a−x)(R₃)_a.
```
Only a has nonzero F₄ in R₃; in the modified R₂ support S(H), y,e are killed and again only a can have nonzero F₄. Hence W_a=ρ A_a. Also the actual two-mark product at a and (R₃)_a≠0 give
```
G_a A_a = −U(a)ν(c,x)−L₃(a)A_a.
```
All displayed expressions are affine in x. No division by F₃,a or G_a.

## The unknown B can be eliminated without dividing by it

Put H_h=I−h, L=L₂(H_h) and Q(h)=h²−σh+Z=2L+B. The true signed identities Mb=H′b, H′d′=B Md′ and 2M(H′²b)=M²(H′b)+H′M(H′b) imply, at every actual site,
```
2H_h Q(h)bᵢ = ((4+B)H_h−4B)(R₂)_i−3B (R₃)_i,
4(Md′)ᵢ       = 3(R₃)_i−(H_h−4)(R₂)_i+2H_h bᵢ .
```
The second follows directly by applying M to d′=M²b−L₂(H′)b and using the parameter-free signed cubic. Define
```
V_h = [2H_h−(H_h−4)L]W_h+3LΔ_h A_h,
T₀,h=4H_hW_h,   T₁,h=(H_h−4)W_h−3Δ_h A_h,
Γ_h = 2g_h(h−x)Δ_h H_h Q(h).
```
Multiplying the original quantities by Γ, the two equations give the following **polynomial identities**:
```
Γ_h bᵢ  = T₀,h+B T₁,h,     Γ_h d′ᵢ = B V_h,     Γ_h (Md′)ᵢ = H_h V_h.
```
For the middle one expand 2H_h(2L+B)W_h−L(T₀+B T₁). For the last expand 2H_h(2L+B)[3ΔA−(H_h−4)W]+2H_h(T₀+B T₁)=4H_h V. In particular the last identity is **not** obtained by cancelling B from H′d′=B Md′. They remain true if B=0, Q(h)=0, h′=0, Δ_h=0 or bᵢ=0.

The six-row matrix of columns (V_h,H_h V_h,G_h T₀,h,G_h T₁,h) therefore has rank ≤3: the original column relation is column3 + B·column4 = αB·column1 + η·column2. Its coefficient of column3 is always one. This is merely a necessary rank condition, so secondary drops of rank cannot be lost. At c multiply the complete row by sc to use sc·G_c=U(c)−sc L₃(c); at a use W_a=ρA_a and the displayed polynomial G_a A_a. Every entry is now a genuine polynomial in z,x, with degree ≤1 in x. There is no assumption about which original last clock receives which mass. Unlike replacing Md′ by H′d′/B, this polynomial four-column condition covers all original B, including the case where the signed quadratic defect is supported only at the terminal clock.

## Exact paid factors, lifted elimination and audit

Work in the original rational coefficient algebra ℚ[q,u]/(D₈(q),u²−2u−1), v=2−u, for the [irreducible degree-eight q](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md). Each required coefficient-field q-unit is inverted with exact rational polynomial Euclid. Label the rows 0…5 by (u,v,t,z,c,a). For each of the 15 four-row subsets C in lexicographic order (starting at 0) compute its 4×4 determinant from the actual scaled pencil. Its retained polynomial M_C is the quotient by
```
(z−c)^#{i∈C:i∈{0,1,2,3}} · (z−z_*)^[4∈C]
 · ∏_{i∈C, i≠3}(z−hᵢ)^[3∈C],
```
where z_* is the unique, physically forbidden zero of sc. At i=3 no z−z factor is taken. Each listed root is forbidden by the already-paid five-/seven-site distinctness or sc≠0, including z=a when it occurs. Every original division is made coefficientwise in z and multiplied back in the rational algebra. No unknown B, vanishing raw weight, or modularly observed common component is removed. The exact bidegrees (z,x) are (10,4) when 3∈C and (8,4) otherwise.

Use only the following two resultants in x (both padded to quartic/quartic):
```
R = Res(M₀,M₁),
L = Res(M₈+M₁₂, M₁₃+M₉).
```
Here indices 0,1,8,12,13,9 mean respectively the subsets (0123),(0124),(0245),(1245),(1345),(0345). Both summed pairs are symmetric under the two donor orders. At the original finite x, all minors must vanish together, hence R(z)=L(z)=0 without assuming any leading x-coefficient on this special fibre. Each projection has original degree ≤4·8+4·10=72 in z. The exact original reductions preserve all polynomial degrees and every rational denominator; at each complete proof place the two final degrees are exactly 72 and the two reduced polynomials are coprime:
```
p    q     u possibilities   [z⁷²]R    [z⁷²]L    Res_z(R,L)
191  138   58,135              112        53          152
233   35   86,149               68       139           59 .
```
Indeed at each prime D₈ retains degree and its chosen q root is simple, giving a Hensel embedding of abstract ℚ(q). Both roots of the monic donor quadratic reduce distinctly and are covered over any extending place, whether or not that quadratic splits over ℚ(q). Each place by itself proves the contradiction. R's unit leading degree makes any original z algebraic and integral, so its finite reduction would annihilate both original projected conditions, contrary to the certified degree-72 Bézout sum. The argument needs no valuation bound on x, y, Z, B, a weight or a tap, and cannot discard a point specializing onto a former gap. The row-scaling and projection remain valid on fibres that lose the x-leading coefficient or on which an entire scaled row is zero.

## Replay

* `python3 -Bu certify.py` (python-flint 0.9) rebuilds all 15 original quotient minors with literal division/multiplication, their full coefficient denominator audit and both independent complete modular resultants from [the matrix construction](pencil.py).
* `python3 -Bu direct.py` (stdlib) per place and orientation reconstructs 450 literal strictly triangular heads via ordinary R₄,R₃ moment reads. It fits the true null feature and solves actual R₂ cardinals; 1,h,F₃,hF₃ residuals give the two new F₃ readings. It does **not** use the first signed recurrence to get b: independent degree-five ordinary R₁ cardinals on all nine earlier sites supply its affine undivided Q(h)bᵢh′ numerator. Trial product evaluations recover the four scaled columns, checking two parameters and a third and directly checking d′=0 at B=0 whenever that trial permits division. The original proof above, not the trial grid, covers physical zeros. After 150 independent size-eight Sylvesters, interpolate the two z projections and check two fresh z values and a final size-144 determinant.
* `python3 -Bu kernel.py` checks the [module-first stock certificates](../../lean/RKCert/ReviewedNative/SDIRK9FreeSecondSlackFifth.lean); `python3 -Bu stock.py LEAN EMPTY_DIR` checks a separate public importer. These are finite Bézout arithmetic checks, not a native proof from HasOrder.
