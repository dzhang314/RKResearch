# Neither fifth can repeat any incoming height-one or height-two clock

Assume characteristic zero, ordinary order 9, strict SDIRK width ≤13, exact active path depth 7, ordinary cubic rank 2 with β=0, second slack start ℓ=2 and actual third singleton k=3. Write the seven early nonsource shifts in height order as (u,v,t,z,c,r,s), where u,v=1±√2 in either order, t=2q, c=3q and (r,s) are the fourth pair. These seven sites are [pairwise distinct](../sdirk-nine-seven-edge-third-free-fourth-match-fibres-excluded/README.md), and [at most one fifth can repeat any of them](../sdirk-nine-seven-edge-third-double-fifth-matches-excluded/README.md). **No fifth is u, v, t or z.** With the [separate third-singleton proof](../sdirk-nine-seven-edge-third-fifth-matched-third-excluded/README.md), both fifths therefore avoid every nonsource clock through height three. A fifth equal to a genuine fourth, or both fifths new, is not excluded here. Neither the silent source clock nor an individual ordinary output weight is assumed to be distinct/nonzero. The 13–14 gap is unchanged.

## The physical monic fourth line with all its singular slopes

Use the linked source's N=A/γ−Id, h=N1, Rⱼ=bᵀNʲ, Fⱼ=Nʲ1, I=7q and normalized exact scalar model μⱼ,Lⱼ. The first four nonsource sites are O₄=(u,v,t,z), U their monic nodal. F₃ vanishes there, and F_c=U(c)/sc≠0. Select any one h from O₄ as the matched fifth. Its sister e=Y/D−h is distinct and none of the seven earlier sites, with the true D≠0. The monic fourth nodal E=(X−r)(X−s) satisfies E(h)≠0. The literal signed mass transfer gives S(X)=DX²−YX+h(Y−Dh), B the affine tilt, W=S(hᵢ)R₂,ᵢ=B(hᵢ)R₃,ᵢ+δᵢ; δ_r=δ_s=0. Its prescribed functional is Ψ(f)=μ₂(Sf)−μ₃(Bf) in the paid degrees. Write V_i=U/(X−i), Uc=U(c). At the four old sites define the **linear in P** numerator and fixed residual
```
Aᵢ(P)=Uc μ₃(P Vᵢ)−sc μ₃(P L₃)Vᵢ(c),
dᵢ=Uc Ψ(Vᵢ)−sc Ψ(L₃)Vᵢ(c).
```
Thus Aᵢ(E)=Uc Vᵢ(i)E(i)R₃,ᵢ and dᵢ=Uc Vᵢ(i)δᵢ. At the matched site W_h=0. Its true condition is the **undivided** B(h)A_h(E)+d_h E(h)=0. In the original degree-16 ordered-donor field K=Q(q,u), B(h) and d_h have constant gcd in K[z], so E(h)≠0 proves B(h)≠0. We may write E=(X−h)(X−j)+B(h)w for any physical solution. Its undivided line is
```
a j−b w=d,   a=A_h(X−h),   b=B(h)A_h(1)+d_h,   d=A_h(X(X−h)).
```
For h=u,v,t only, divide (a,b,d) by the true gap z−c. No constant term has been lost: after this cancellation the original a,b have gcd 1 for **all four** choices. Reduce −d/b modulo a using Euclid to get w₀; j₀=(d+bw₀)/a is an exact polynomial quotient, not a localization at a physical point. Then for every finite original z the complete line is
```
(j,w)=(j₀+b k,w₀+a k).
```
At a(z)=0 the unit b(z) recovers k from the first coordinate; elsewhere use the second. This takes no physical quotient by the potentially zero fifth-calibration slope. The degrees of (a,b,d,j₀,w₀) are (1,2,1,1,0) for fixed labels, (2,5,2,4,1) for h=z.

## Exact projection at finite points and at infinity

Use the four old (u,v,t,z,c)≠h scaled signed rows and the [whole seven-row first mark](../sdirk-nine-seven-edge-third-fifth-matched-third-excluded/README.md#general-collision-safe-first-mark-of-the-entire-signed-rank-matrix). Each row is affine in k. At an O₄ site the numerators for E(i)R₃ and E(i)W are Aᵢ(E) and B(i)Aᵢ(E)+E(i)dᵢ (common factor Uc Vᵢ(i)). At c they are sc μ₃(EL₃) and B(c)sc μ₃(EL₃)+E(c)sc Ψ(L₃), with common denominator Uc. Clear its F₃−L₃ factor using the already paid sc. Each physical 4×4 minor vanishes; no signed β′ or individual b is divided. The coefficientwise divisions in rows and minors are explicitly rebuilt in the original field: only incident pairwise old gaps and nonzero sc occur, exactly as listed on the 'original paid contents' lines in original-exact.txt. No finite limiting coincidence has been thrown away from the reduced common support.

Let f₀,…,f₄ be these quartics in k (row subsets in increasing order). For the pair f=f₀ or f₁ put
`G(z,x)=a(z)^4 f(z,(x−w₀)/a(z))`,
expanded by the binomial formula in K[z,x]. This coordinate transform is used **only as a polynomial identity for degrees**, not to drop points with a=0. The two quartics' resultants satisfy Res_x(G₀,G₁)=a¹⁶ Res_k(f₀,f₁) identically, by the affine substitution in the degree-four homogeneous resultant. For h=u,v,t, the original coefficients [xʲ]G have degrees 13+j. The Sylvester terms select four coefficients from each of the two quartics and their eight indices sum to 16, so deg Res_k≤8·13+16−16=104.

For the moving site h=z the actual [xʲ]G have degrees 24+2j. With the **same** coefficient-field n=−lc([x³]G)/(4lc([x⁴]G)) for both quartics, form J(z,y)=z⁸G(z,(n+y)/z²). The original [yʲ]J degrees are exactly 28+j; the additional shared tangent at z infinity is earned by literal coefficient arithmetic in K, not reduction. Now Res_y(J₀,J₁)=z³² a¹⁶ Res_k(f₀,f₁), so deg Res_k≤8·28+16−32−32=176. This calculation does not impose z≠0 on a physical point.

At both p=233,q=85 and p=1009,q=277, using the smaller donor residue, the defining irreducible degree-16 polynomial has a simple root. The source checks p-integrality of every original quartic and E-parameter coefficient and evaluates all five polynomials at the chosen K-place. The displayed first resultant attains its proved bound (104 or 176) at **both** places. Thus every true z is algebraic and valuation-integral at either place in any extension. All ten reduced resultants give squarefree common degree 60 for each of the three fixed h and 110 for moving h. At every irreducible residue factor at least one actual f has leading k⁴ coefficient a unit; hence the true k is integral; all five reduced quartics have a common **linear** gcd determining k. Therefore E and both true fourth roots are integral there. These are multiplicity-free complete residue covers with 60/60/60/110 base degrees per place, not counts of surviving real or algebraic tableaux. No reduction assumes a particular embedding of a physical root.

## Genuine fifth square and independent physical replay

Recover R₃ at five old sites by their E cardinals, and (R₃,R₃F₃) on r,s by the known 1,X scalar and F₃ moments. On the six unaffected sites take R₂=W/S. The explicit checks at each joint residue include D,sc,the old and fourth gaps, both live fourth R₃ and every required S in the entire quadratic algebra, without choosing a preferred fourth root. Subtract these six contributions from the actual grade≤8 targets μ₂(1), μ₂(X), μ₂(L₃), μ₂(XL₃), μ₂(L₃²). The first four solve the two pooled masses m_h,m_e and weighted F₃ moments p_h,p_e at h,e. The squared residual Q and the individually live new-fifth reciprocal x give
```
G₀+G₁x=Q−p_e²/m_e−p_h² x=0.
```
Here F₃=0 on the **old** h; the new fifth F₃ is p_h x. m_e is a checked unit. Three unaffected signed rows and the new fifth row divided by its own live R₂ give a separate raw affine rank condition Δ₀+Δ₁x=0. Their slope wedge Δ₁G₀−Δ₀G₁ vanishes necessarily even if either or both slopes vanish, without asserting integrality of x. At all 35 irreducible component occurrences the norm of an exhibited wedge in the full fourth quadratic is nonzero. All quantities used for this comparison have checked integral coefficients, with the actual denominators units at the same complete place. Both fourth orders and possible zero ordinary b are retained. The independent literal route chooses the true splitting field, reconstructs all ten strict tap rows including the new fifth and its sister, then recovers that norm from the actual squared path and signed determinant at three split reciprocals for both orientations. The affine dependence was proved above, not guessed from three values.

## Reproduction

Install python-flint 0.9.0 and use the immutable sibling geometry from the SOURCE manifest. In this directory:
* `python3 -Bu project.py` rebuilds the degree-16-field coefficients, all global charts, original infinity degree guards and `projection.json` (roughly 1–2 min depending on CPU).
* `python3 -Bu square.py`, `python3 -Bu direct.py` and `python3 -Bu kernel.py` compare the full subsequent arithmetic/physical controls and generate-check the [module-first 35 finite Bézout witnesses](../../lean/RKCert/ReviewedNative/SDIRK9ThirdFifthMatchedEarlier.lean). The two data producers and kernel accept deliberate `--emit` regeneration.
* `stock.py LEAN EMPTY_DIR` compiles the 161 bounded source windows and a separate 161-name public importer. The physical grade transfer, infinity degree and valuation argument are source mathematics, not a native HasOrder theorem.
