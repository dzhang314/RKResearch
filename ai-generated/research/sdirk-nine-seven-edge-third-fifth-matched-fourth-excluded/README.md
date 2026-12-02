# Neither fifth can be a fourth: nine distinct nonsource shifts on the surviving k=3 prefix

Assume ordinary order nine, strict SDIRK width ≤13 over a characteristic-zero field, exact active graph depth seven, ordinary cubic rank two, β=0, second slack start ℓ=2 and actual forward third singleton k=3. **Neither fifth site can share its shift with either of the two fourths.** Together with the [seven distinct early nonsource sites](../sdirk-nine-seven-edge-third-free-fourth-match-fibres-excluded/README.md), the [separate fifth/c exclusion](../sdirk-nine-seven-edge-third-fifth-matched-third-excluded/README.md), and the [four other old exclusions](../sdirk-nine-seven-edge-third-fifth-matched-earlier-excluded/README.md), all nine nonsource shifts through the actual fifth pair are pairwise distinct. One may still coincide with the silent source. This is a necessary geometry, not a width exclusion; the completely distinct prefix, other ranks, slack profiles and depths remain open, and the global minimum remains 13–14.

## Marked fourth is a genuine algebraic parameter

Use the [source-only true transfer](../sdirk-nine-seven-edge-second-slack-third-source-only-fifth-sum/README.md): h=N1, N=A/γ−Id, Fⱼ=Nʲ1 and Rⱼ=bᵀNʲ. Name the fourth repeated by a fifth r, the other fourth s, and the other fifth e. Physical r≠s and both fourth R₃'s are nonzero. The two fifth R₂'s are nonzero too. By the [double fifth match exclusion](../sdirk-nine-seven-edge-third-double-fifth-matches-excluded/README.md), e is distinct from r,s and all of O=(u,v,t,z,c), where t=2q,c=3q,u+v=2,uv=−1 and q is in the original irreducible diagonal field. All seven early sites are distinct. There is no identification of the two actual stages at r, their F₃ readings, or their individual weights.

The true fifth sum gives D≠0 and e=Y/D−r, with D,Y affine in z. Write τ=r(Y−Dr), S(X)=DX²−YX+τ and B the known affine tilt at τ. The original W=S(h)R₂=B(h)R₃+δ has δ_r=δ_s=0. Thus S(r)=0 and R₃,r≠0 imply B(r)=0, without division by S(r), a signed parameter, a tilt slope or an ordinary weight. In the original K=Q(q,u), expanding this as a polynomial in z gives
```
B(r) = η(r) z−ν(r),     deg η=deg ν=3,     gcd(η,ν)=1.
```
Both degrees, the exact affine dependence, and the Euclidean gcd are verified in K[r] before reduction. Therefore every physical r has η(r)≠0 and z=ν/η, including any case where B is the zero polynomial in its clock argument. This chooses the matched **label**, not an execution order on the two fourths.

## Six true affine rows in s, with original denominator and degree guards

Let E=(X−r)(X−s), U=(X−u)(X−v)(X−t)(X−z), sc=μ₄(U)/μ₇(1), F_c=U(c)/sc≠0. Use the [physical signed four-column relation and exact first mark of all seven rows](../sdirk-nine-seven-edge-third-fifth-matched-third-excluded/README.md#general-collision-safe-first-mark-of-the-entire-signed-rank-matrix), now taking **all five old rows** of O plus the whole first mark. This does not count the earlier r row as an extra fifth: scaling it by S(r) makes it zero, and the marked identity is valid regardless. At an old i≠c with V_i=U/(X−i), use unscaled fourth numerators
```
A_i=U(c)μ₃(E V_i)−sc μ₃(E L₃)V_i(c),
d_i=U(c)Ψ(V_i)−sc Ψ(L₃)V_i(c),
W_i=B(i)A_i+E(i)d_i,     Ψ(f)=μ₂(Sf)−μ₃(Bf).
```
A_i and W_i stand for E(i) times true R₃ and W after multiplication by U(c)V_i(i). At c use A_c=sc μ₃(EL₃), d_c=sc Ψ(L₃) (denominator U(c)), and clear the F_c denominator by sc. All old F₃ coordinates other than c vanish. Substitute the known signed rank columns and the source's μ₃ and F₃ extensions in the first mark. These six rows are **polynomial in independent z,r** and affine in s, before using B(r)=0.

For each affine row of z-degree d=3,3,3,7,3,2 respectively, homogenize its eight coefficients by ηᵈ and substitute z=ν/η. The original single-variable row factors removed, in order on O and the complete mark, are the paid numerators of
```
(z−c)(r−u), (z−c)(r−v), (z−c)(r−t), (r−z), sc·(r−c), 1.
```
Here every nonconstant z-expression has been homogenized separately by η to its original z-degree. Each four-row subset C gives a quartic in s. If C contains the moving z row, divide by three further original r polynomials: one ν−oη for each other old o∈C, and η for the entire mark if present; otherwise no further factor. Exact division of every coefficient in K[r] is checked. All these gaps are known on the original tableau, before reduction. There is no discarded r=s, e collision, modular content or unknown signed denominator in this process.

The [original construction](original_fourth.py) and [projection](project.py) verify that all five s-coefficients of each retained quartic have r-degree 27 for the subsets containing z and 24 otherwise. The first two subsets (u,v,t,z) and (u,v,t,c) thus give a padded quartic/quartic resultant of r-degree at most 4·(27+24)=204, and a simultaneous true point must annihilate all 105 pairwise resultants. At **each** p=233,q85 and p=1009,q277 the simple root of the defining degree-16 ordered-donor polynomial gives a coefficient-field place; reduction checks denominators of every coefficient, and the first resultant attains its full degree 204. Hence the physical r is algebraic and integral at either chosen place under every prolongation. The complete reduced common gcd of the 105 resultants is squarefree degree 120, with irreducible degrees respectively (2,4,9,105) and (2,4,44,70). At every factor η is a unit, so z transports, and at least one quartic is truly degree four, with common linear s gcd, so every actual s is integral and specializes to the recovered root. Two independently complete places are used, not a finite-field-only claim.

## Keep both individual stages at r

Using E-cardinals at O and two 1,X residuals for R₃ and R₃F₃ on r,s gives the actual unpooled fourth F_r,F_s, since R₃,r and R₃,s are units at every covered residue. All old S(i),S(s), all required gaps, D,sc and F_c are units there. This determines R₂=W/S on the six unaffected early sites O and s. Subtract their contributions from μ₂(1), μ₂(X), μ₂(L₃), μ₂(XL₃) and μ₂(L₃²). The 1,X residuals give pooled masses m_r,m_e and pooled R₂F₃ readings p_r,p_e at r,e. The new fifth at r has a free nonzero mass 1/x and therefore F₃=F_r+κx, κ=p_r−m_rF_r. The unknown x need not be integral. For the actual squared residual Q, the literal grade-eight two-mark product gives
```
G₀+G₁x = Q−p_e²/m_e−2F_r p_r+F_r²m_r−κ²x =0.
```
m_e is a separately verified residue unit. Three unaffected signed rows and the new fifth row after dividing by its own nonzero R₂ give Δ₀+Δ₁x=0. The original Δ₁G₀−Δ₀G₁ must vanish, even if either slope drops. The [direct field read](square.py) exhibits a nonzero such wedge in each of the eight complete residue fields, without assuming any unknown tap, weight, x or signed parameter integral. The [independent literal control](direct.py) rebuilds the ten triangular tap rows, including both stages at r, and computes the affine squared path and determinant at three split values for both fourth orders. The two computations agree on the entire nonzero finite-field element. Neither a vanished pooled contribution nor a comparison of raw weights on the two r stages is used.

## Replay

With python-flint 0.9.0, run `python3 -Bu project.py` (original field and complete joint cover, roughly 1–2 minutes), then `python3 -Bu square.py`, `python3 -Bu direct.py`, `python3 -Bu kernel.py`. Each data producer and the kernel can deliberately regenerate via `--emit`. The [module-first stock arithmetic](../../lean/RKCert/ReviewedNative/SDIRK9ThirdFifthMatchedFourth.lean) has 63 bounded windows for eight finite polynomial Bézout identities; `stock.py LEAN EMPTY_DIR` tests a fresh public consumer. This is not an end-to-end native HasOrder proof.
