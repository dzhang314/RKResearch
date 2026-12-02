# Neither fifth clock can equal the actual third singleton c=3q

Assume a characteristic-zero, ordinary order-nine strict SDIRK tableau of width ≤13, exact active depth seven, ordinary cubic rank two with β=0, second slack start ℓ=2 and actual third singleton k=3. Its [seven early nonsource clocks](../sdirk-nine-seven-edge-third-free-fourth-match-fibres-excluded/README.md) are pairwise distinct, and [at most one fifth repeats any of these](../sdirk-nine-seven-edge-third-double-fifth-matches-excluded/README.md). **Neither fifth can equal c=3q.** Other possible single matches (including either fourth), entirely new fifths, higher depths, other rank/slack profiles and the 13–14 stage interval are separate.

Write h=N1, N=A/g−Id, Fⱼ=Nʲ1, Rⱼ=bᵀNʲ. The five old shifts are O={u,v,2q,z,c}, and the fourths r,s have monic E=(X−r)(X−s). The [source-only physical transfer](../sdirk-nine-seven-edge-third-free-fourth-match-cover/README.md) gives F₃=0 below c, F_c=U(c)/sc≠0 with U=(X−u)(X−v)(X−2q)(X−z). R₃ only sees the seven nonsource sites and is individually live on both fourths. D≠0, Y are the affine fifth-sum data; S=DX²−YX+τ kills both true fifths, and B is the affine tilt for W=S(h)R₂=B(h)R₃+δ. The δ vanish on both fourths. Signed β′ is unconstrained and no individual b is divided.

## General collision-safe first mark of the entire signed rank matrix

This paragraph holds on the whole seven-distinct prefix before specifying any fifth match. Set wᵢ=(R₃)ᵢ, xᵢ=hᵢ. Extend the paid μ₃ (original scalar moments through degree five) to an arbitrary linear functional μ̂₃ on polynomials of degree≤6 by assigning the missing value μ̂₃(X⁶) arbitrarily; it is **not** an order-ten premise. For deg P≤6 and deg Q≤3 put
```
Σ wᵢ P(xᵢ)       = μ̂₃(P)+[X⁶]P·(sc μ₃(E L₃)−μ̂₃(EU)),
Σ wᵢ F₃,ᵢ Q(xᵢ) = μ̂₃(QL₃)−[X³]Q·μ̂₃((X−c)E L₃).
```
In the first equation subtract [X⁶]P·EU, monic of degree six. Its true contribution at the seven sites is E(c)U(c)w_c=sc μ₃(E L₃) by the paid F₃ cardinal. In the second subtract [X³]Q·(X−c)E from Q **before** multiplying by L₃. The true F₃ contribution of that monic cubic is zero on all seven sites. The remaining terms now have paid scalar/marked degrees. Therefore neither result depends on the arbitrary continuation.

For the old residuals δ let Ψ(P)=μ₂(SP)−μ₃(BP) where the displayed products have paid degree. One only needs Ψ on degree≤3 and L₃. Write P=UQ+R with deg R≤3. Then the known correction ∑δᵢP(xᵢ)=Ψ(R)+sc Ψ(L₃)Q(c), because only c can contribute to UQ, and δ_c=Ψ(L₃)/F_c. Similarly ∑δᵢGᵢP(xᵢ)=Ψ(L₃)P(c)−∑δᵢ L₃(xᵢ)P(xᵢ), Gᵢ=F₃,ᵢ−L₃(xᵢ).

Use the four true signed columns of the [undivided signed-parameter lemma](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#the-unknown-b-can-be-eliminated-without-dividing-by-it):
`(A,lA,4lWG,[(l−4)W−3Sw]G)`, with l=I−h, I=7q, L=L₂(l), A=[2l−(l−4)L]W+3LSw. Sum these entire seven rows times their actual clock h. Substitute W=Bw+δ, use the preceding two exact scalar continuations and the δ sums. The pure w terms have clock degree≤6, and the wF₃ terms degree≤3; no unearned higher moments enter. The resulting row is affine in the two monic fourth coefficients: its only E dependence is through the two displayed continuation corrections. The first entry of this particular marked sum is identically zero (it uses only independent standard paid moments). The marked row is a true linear combination of the signed rows and remains a **polynomial** at a limiting E(xᵢ)=0. Using instead one separately marked fourth combination and dividing by E(xᵢ) would obscure this cancellation. More generally it can be paired with the five old true scaled rows from the monic E cardinal calculation. This fact is a reusable identity, not a dimension/existence claim in the general free-(z,τ) chart.

## Third-matched fifth: original parameterization and finite projection

Suppose one fifth is c, so its partner e=Y/D−c does not meet the seven early sites (and differs from c). Necessarily τ=c(Y−Dc); S(c)=0 implies W_c=0. Put nⱼ=μ₃(Xʲ(X−c)L₃) for j=0,1, n₀≠0, and k₀=Ψ(L₃). Then
`B(c) μ₃(E L₃)+k₀ E(c)=0`.
B(c) and k₀ are actually affine coprime polynomials of z over the original ordered-donor field, checked without reduction. If B(c)=0 then k₀E(c)=0 is impossible by the paid fourth gap E(c)≠0. Therefore set w=E(c)/B(c) here (this scalar w is **not** an individual R₃). All possible monic fourth nodals satisfy
```
E(X)=(X−c)(X−n₁/n₀−J w)+B(c)w,
J=[B(c)μ₃(L₃)+k₀]/n₀.
```
Indeed write E=(X−c)(X−j)+E(c) and substitute into the preceding undivided equation. No nonzero slope in w is required.

Take the signed rows at u,v,2q,z and the entire seven-row first mark. Each of these five rows is affine in w. At an old o let U_o=U/(X−o); clearing by U(c)U_o(o), the actual w_R=R₃ multiplier E(o) gives numerator a_o=U(c)μ₃(E U_o)−sc·μ₃(E L₃)U_o(c), and the scaled δ numerator d_o=U(c)Ψ(U_o)−sc·k₀U_o(c). Thus the scaled W numerator is B(o)a_o+E(o)d_o. All original divisions executed in `marked.py` after these polynomial rows are **only** z−c on each of the four individual rows, then the true nonconstant pairwise old gaps z−u,z−v,z−2q of the rows participating in the chosen minor; every coefficientwise remainder is checked in the actual coefficient field. No E(o), k₀ or modular common factor is silently cancelled. In particular no residual fourth-clock coincidence is dropped from the numerical support merely for being a coincidence.

`project.py` builds the five original divided quartics, with z-degree of the wʲ coefficient d+j, d=9,8,9,9,9 in order. For two quartics the Sylvester determinant's selected w indices sum to 16. Pair (0,2) has upper z degree 4(9+9)+16=88 and **attains** 88 at each designated complete place. Both coefficient-field places (271,q192 and 1009,q277 with smaller donor residues) give simple roots of the original irreducible degree-16 compositum polynomial, and every original coefficient denominator and z-leading unit is checked. Any physical z is algebraic and integral at either such place in any prolongation. The gcd of all ten reduced z-resultants is squarefree degree 50; at every irreducible factor a true minor has full w degree four with unit leading coefficient, so w also specializes there. All five minors have linear common w gcd at that same factor. The full base degrees are 1,3,6,9,31 and 1,2,4,43 respectively. Both E coefficients are therefore integral; its specialized discriminant, all seven clock gaps and the required row divisions in the next test are directly checked.

## Original squared path, without reducing the unknown individual fifth split

Take the unscaled original R₂,F₃ data at the six unaffected early sites: u,v,2q,z,r,s. On the old first four, F₃=0 and the E-cardinal/δ formulas give R₂=W/S. On r,s use the two ordinary scalar and F₃ residuals for 1,X to obtain w_r,w_s,w_rF₃,r,w_sF₃,s; then R₂=Bw/S. Every required S and both individual w_r,w_s are units at both complete places, in the **entire** reduced quadratic for the fourth pair. Remove the six contributions from the five pure-model targets μ₂(1),μ₂(X),μ₂(L₃),μ₂(XL₃),μ₂(L₃²). Denote the residual reads by m₀,m₁,n₀*,n₁*,Q. They are actually supported on the pooled c and the other fifth e. Hence
```
m_c=(m₁−e m₀)/(c−e),  m_e=m₀−m_c,
p_c=(n₁*−e n₀*)/(c−e), p_e=n₀*−p_c.
```
Let x be the reciprocal of the individually live (R₂) of the **new** fifth at c, not the older third. Then its F₃ is F_c+κx, κ=p_c−m_cF_c; the other fifth F₃ is p_e/m_e. Here m_e is verified to be a unit. Since Q is the actual squared path moment at grade 2+3+3=8, one original linear equation in x is
`G₀+G₁x=Q−p_e²/m_e−2F_c p_c+F_c²m_c−κ²x=0`.
Neither the split x nor either individual weight at c is assumed integral.

The unscaled signed row of the new c fifth has R₃=0; after dividing by its live R₂ the row is
`(P,lP,4l(F_c−L₃(c)+κx),(l−4)(F_c−L₃(c)+κx))`,
l=I−c, P=2l−(l−4)L₂(l). With three unaffected early rows the original rank gives Δ₀+Δ₁x=0. Eliminate x without dividing by either slope: Δ₁G₀−Δ₀G₁=0. `square.py` finds a nonzero norm of this residual in each full quadratic carrier at both proof places. Its coefficients are integral after the explicit same-point guard checks above, so its nonzero reduction excludes the original regardless of ramification, the sign or integrality of x, or potential zero original signed β′. Norm nonzero also covers both fourth assignments in split algebras.

## Replays

* `python3 -Bu project.py` (python-flint 0.9.0) reconstructs all original coefficients and byte-compares `projection.json`. `python3 -Bu square.py` independently uses its full joint support to reconstruct the marked quadratic, unknown-split determinant and `square.json`. Each supports deliberate `--emit` regeneration.
* `python3 -Bu mark_control.py` uses 40 true eight-row prefixes with no imposed fifth coincidence to check the exact marked identity with two different assigned values of the **unpaid** top μ̂ moment. `python3 -Bu direct.py` reconstructs the full literal ten-row prefix in each actual fourth splitting field (up to degree 86), including the two original fifth tap rows. Three trial split reciprocals check the proven affine dependence of both genuine equations, both fourth orientations and the full recorded norm element; these fixture choices are not restrictions on the actual x.
* `python3 -Bu kernel.py` checks the [module-first finite polynomial Bézout windows](../../lean/RKCert/ReviewedNative/SDIRK9ThirdFifthMatchedThird.lean); `stock.py LEAN EMPTY_DIR` compiles source and fresh consumers. The grade and valuation transfer remain a source proof, not a native HasOrder theorem.
