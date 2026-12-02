# At most 3,690 values of the formerly free second clock per diagonal

Consider characteristic zero, ordinary order nine, strict SDIRK width at most 13, exact active dependency depth seven, ordinary cubic pure rank two, zero ordinary parameter, second slack start ℓ=2 and forward singleton k=3. The actual root q fixes the diagonal; u,v=1±√2, the two second shifts are 2q and z, and the third is c=3q. **For each fixed q, at most 3,690 distinct algebraic values of z can occur.** This counts eligible off-second shifts, not real tableaux or fourth/signed fits, and does not assert any eligible value is realizable. The bound accommodates both ordered donor choices. Other ranks, graph phases and widths are outside this conclusion.

The [entire nine-site prefix](../sdirk-nine-seven-edge-third-fifth-matched-fourth-excluded/README.md) is distinct except possibly at the silent source; [the signed first-pair parameter β′ is nonzero](../sdirk-nine-seven-edge-third-zero-signed-parameter-excluded/README.md). The latter is paid only where needed, not as a projection localization. The proof defines an explicit characteristic-zero covering polynomial by its original homogeneous resultant; no expansion or real isolation of its z coefficients is claimed.

## Original projective equations, including an everywhere-polynomial quartic

Use the preceding packets' O=(u,v,2q,z,c), I=7q, N=A/γ−Id, Fⱼ=Nʲ1, Rⱼ=bᵀNʲ, and ℓ_i=I−hᵢ. Write fourth nodal E=(X−r)(X−s)=X²+C X+π and fifth S=DX²−YX+τ. Projectivize as T=[1:τ], Evec=[1:π:C], Λ=[λ₀:λ₁:1:β′]. All are genuine projective points, not assumed finite after reduction.

The [true signed cubic rank relation](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#the-unknown-b-can-be-eliminated-without-dividing-by-it) gives six trilinears in (T,Evec,Λ): use all five scaled old O rows, and the [whole seven-site first mark](../sdirk-nine-seven-edge-third-fifth-matched-third-excluded/README.md#general-collision-safe-first-mark-of-the-entire-signed-rank-matrix). On a physical site, set l=I−h, L=L₂(l); S,R₃,W=S R₂ are evaluated there. The columns are proportional to
```
V=[2l−(l−4)L]W+3L S R₃,       lV,       4lWG,       ((l−4)W−3S R₃)G,
G=F₃−L₃(h).
```
The shared linear relation has normalized coefficient 1 on the third column. The E-cardinal formulas from the linked first mark also prove actual affine-linear dependence in E's two monic coefficients for each entire row. The source evaluates a spanning set in the monic E-plane and at τ=0,1, then homogenizes linearly in both groups. These are bona fide homogeneous equations, including infinite directions.

For an **independent** seventh homogeneous equation, use the [four-dimensional K′₄ and ordinary weight transport](../sdirk-nine-seven-edge-third-zero-signed-parameter-excluded/README.md#two-independent-original-physical-tests). Since β′≠0 and H′d′=β′Md′, the signed pure space contains d′,H′d′,(H′)²d′ and R₄−L₄(l)b. The ordinary quartic pure column gives diag(b)(F₄−L₄(h))∈K′₄ as well. No four of those signed columns are assumed independent. On all five old sites F₄=0 by height. Their five-column determinant vanishes.

Here it has an entirely **polynomial** representative, not a rational test with a hidden exceptional divisor. For h_i among the first four, write U the old four nodal, V_i=U/(X−h_i), g_i=U(c)V_i(h_i), and at c use g_c=U(c). The earlier genuine cardinals give polynomial A_i=g_i E(i)R₃,i, W_i=g_i E(i)S(i)R₂,i. More explicitly for i≠c use
```
A_i=U(c)μ₃(E V_i)−sc μ₃(E L₃)V_i(c),
δ_i^num=U(c)Ψ(V_i)−sc Ψ(L₃)V_i(c),   W_i=B(i) A_i+E(i)δ_i^num,
```
and at c use A_c=sc μ₃(EL₃), δ_c^num=sc Ψ(L₃). The independent R₄ cardinal becomes
```
g_i R₄,i=−V_i(c) μ₄((X−c)V_i)   (i≠c),      g_c R₄,c=μ₄(U).
```
Indeed U(c)=(c−h_i)V_i(c); no division by h_i−c survives. Set l=I−h_i, L=L₂(l), and define
```
P_i=[2l−(l−4)L]W_i+3L S(i) A_i,
T_i=4l W_i λ₂+((l−4)W_i−3S(i)A_i)λ₃,
Γ_i=2l(2L λ₂+λ₃).
```
The five rows of the quartic transport determinant Q are
```
(P_i, lP_i, l²P_i,  Γ_i S(i)E(i)[g_i R₄,i]−L₄(l)T_i,  −L₄(h_i)T_i).
```
On the actual affine physical chart the last two columns are row-scaled by g_i E(i)S(i)Γ_i from the two quartics. Multiplying the first three columns by actual β′ yields the identically row-scaled signed quadratic, its H′-mark, and double mark. Removing this **global nonzero physical scalar** is valid; no rowwise Γ or unknown weight was divided. Evaluate the display with λ₂,λ₃ homogeneous, and every factor of S,B,Ψ using [T₀:T₁] and of E using [E₀:E₁:E₂]. For example the τ-independent S terms acquire T₀. Thus det Q has multidegree (5,5,2) on P¹×P²×P³, including its boundary. Both the cubic and quartic symbolic rows are divided, in their **original** coefficient ring K[z], just by z−c at u,v,2q and by sc≠0 at c. All remainders are verified zero; no root at a specialization is discarded in the proof of nonvanishing.

## The covering polynomial and its z-degree

Over K=Q(q,u), define R_Q(z) to be the multihomogeneous resultant on X=P¹_T×P²_E×P³_Λ of the six (1,1,1) forms and the (5,5,2) determinant above. It vanishes at every physical z, also when the specialized six-form carrier has rank loss or a positive-dimensional fibre: all seven then still have a common point on X.

For clarity, the universal incidence on X of seven forms in their projective coefficient spaces is an irreducible bundle of seven independent hyperplane conditions, hence its projective image is the resultant locus. Generic complementary six basepoint-free forms meet in the mixed Bézout number on X; fixing them makes the equation a product of one hyperplane per point of that generic intersection. This gives a hypersurface, its universal degrees in each coefficient group, and the common-projective-root criterion used here. Write t,e,l for the three hyperplane classes, with top monomial t e² l³. In each trilinear coefficient block the degree is the coefficient of that monomial in (t+e+l)⁵(5t+5e+2l), namely 50+100+60=210. In the last block it is the top coefficient of (t+e+l)⁶, namely 60.

The original literal coefficients of T₀,T₁ for the six trilinears have maximum z-degrees (2,1),(2,1),(2,1),(7,6),(2,1),(2,1), totaling 17 in the first entries. For the five rows of Q the pairs are (2,1),(2,1),(2,1),(8,7),(1,0), totaling 15. Thus every coefficient at T₁ power j saves j degrees in z, including after expanding the five-row determinant. Substitute T₁↦zT₁ in all seven forms. Their new maximum z-degrees still total 17 and 15 as above, so their resultant has degree ≤17·210+15·60=4470. Under scaling one of two T coordinates the universal resultant scales by z^780: invariance of the common-root locus makes the scaling a character, exchanging T₀,T₁ gives equal exponents, and scaling both has total exponent 6·210+5·60=1560. The polynomial identity applies at z=0 without dividing a physical z. Consequently deg R_Q≤4470−780=**3690**. Interchanging the donor order only swaps the u,v trilinear rows and two rows of Q (the symmetric old nodal and all remaining data are unchanged). The two orders give the same zero locus up to a nonzero constant.

## R_Q really is nonzero: all projective directions over a single test fibre

At z=2, choose p=233,q85 or p=1009,q277 with the smaller donor root: each is a simple place of K. Every original coefficient denominator is checked. A hypothetical characteristic-zero common point over this fixed z would reduce projectively at any prolongation of this place: independently scale each of the three projective tuples by a component of least valuation, giving nonzero residue tuples. All equations are homogeneous polynomials with integral coefficients there. We show the seven forms have **no such point** in the residue algebraic closure. This proves R_Q(2)≠0 in its defining characteristic-zero field without assuming a particular normalization of the universal resultant modulo p.

For fixed T, multiply each trilinear by all ten degree-three E monomials, viewing the resulting coefficient vectors in the four Λ components times fifteen degree-four E monomials. The 60×60 matrix is M=M₀+τM₁ on the affine T patch. Any true nonzero pair (E,Λ) gives a nonzero annihilating left vector y_(j,a)=Λ_j E^a, |a|=4. At T₀=0, det M₁ is a unit at both places: no infinite-τ projective point. Otherwise D(τ)=det(τI+M₀M₁⁻¹) is squarefree of degree 60, with complete factor degrees (2,6,8,16,28) and (1,1,9,49). Every actual common first-six-form point must be above one of these roots; no converse is needed.

The companion matrix's adjugate recurrence constructs one left eigenvector at all roots simultaneously. Its coordinate y_(2,(4,0,0))=Λ₂ E₀⁴ up to scaling is a unit on all 60 roots. A simple eigenvalue gives a one-dimensional left kernel. Therefore every putative point above it has both Λ₂,E₀ nonzero. Normalize them to 1 and read π,C and Λ_j from the exponents (3,1,0),(3,0,1) and (4,0,0). The verifier reconstructs and checks **all 60 coordinates**, the six trilinears, and det Q≠0 at each complete joint point. It never discards an E- or Λ-infinite stratum by an assumed pivot; the nonzero coordinate rules these out over the entire fixed test fibre. This single projective control proves the original covering polynomial nonzero; it does not exclude arbitrary z or identify 3,690 surviving points.

## Reproduction

With python-flint 0.9.0 use `python3 -Bu certify.py` (original degrees, both complete projective controls), `python3 -Bu direct.py` (rebuild the tensor from literal eight-row prefixes and a different resultant-matrix indexing, check 65 scalar determinants per prime and both fourth orientations in all factors), and `python3 -Bu kernel.py` (finite polynomial Bézout windows). The physical-to-resultant argument is a source proof, not a native HasOrder theorem. `stock.py LEAN EMPTY_DIR` checks a module-first finite-arithmetic file and independent public imports.
