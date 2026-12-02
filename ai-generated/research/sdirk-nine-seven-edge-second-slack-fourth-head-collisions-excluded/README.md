# Fourth singleton: the free fifth sum is fixed by z, and the seven early sites cannot collide

Consider a characteristic-zero ordinary order-nine strict SDIRK tableau at width ≤13, exact active depth seven, ordinary cubic pure rank two, zero ordinary first-pair parameter β, slack start ℓ=2 and forward singleton k=4. Then the sum of the two fifth-height shifts is an explicit nondegenerate fractional-linear function of the off-second shift z, and the seven possible non-source R₃ sites u,v,t,z,c,x,a have pairwise distinct clocks. No individual b or reverse first-pair parameter is assumed nonzero. The future fifth product is arbitrary here, and **an additional dirty fifth of shift zero is not discarded**. A seventh R₃ site coinciding with the separate original source clock 0 is not forbidden by this theorem. This result does not by itself rule out k=4 or decide 13 versus 14.

Use N=A/g−Id, h=c_RK/g−1, I=7q, T=I+2=1/g, H=diag(h), Fⱼ=Nʲ1, Rⱼ=bᵀNʲ, the model Lⱼ and the scalar primitive functional μⱼ as in the [closed fifth-singleton packet](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md). We use its four-column signed reduction, **not its k=5 hypothesis or its conclusion**. The [transport lemma](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/transport.md) applies to the whole ℓ=2 profile.

## Free fifth pair and the extra silent source

The R₃ sites after the original source are the actual shifts u,v=1±√2, t=2q,z, c=3q,x and the on-fourth singleton a=4q. The first five are distinct and x≠c,a; (R₃)_x, F₃,x, (R₃)_a and F₄,a are nonzero by the [true extremal path reads](../sdirk-nine-seven-edge-slack-and-support/README.md). R₄ and R₃ vanish at the source, since it is the only dirty stage in those rows' possible support. In R₂ there are now **two genuinely free fifth-height shifts**, sum Σ and product π. The [true clean-support theorem](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md) allows at most one dirty stage besides the source, at height five with h=0. If all fifths are clean then R₂,source=0 by the true row test R₂d=0 and d_source=1/2. If a fifth is dirty, h=0 forces π=0. Consequently
```
π·(R₂)_source=0
```
always. No cancellation of π from this identity is used.

Let U(X)=(X−u)(X−v)(X−t)(X−z), λ=μ₇(1), sc=μ₄(U)/λ≠0, ν(b,d)=μ₃((X−b)(X−d)L₃). Set
```
J(X)=[(c−X)μ₃((H−a)U)−sc ν(X,a)]/ν(c,a),
C=−μ₃(U+J L₃)/λ,     k_z=U+J L₃+C L₄ .
```
Inside formal μ, H here denotes its integration variable. As in the [original early kernel](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/README.md#1-the-homogeneous-off-fourth-calibration), the true K=U(H)1+J(H)F₃+C F₄−2U(0)d vanishes on the original source and seven earlier sites. This construction is valid even **before** their full distinctness has been proved: from R₃((H−a)U) and the three products R₃F₃ on the distinct c,x,a one gets J(c)F₃,c=−U(c) and J(x)F₃,x=−U(x) without dividing U(x) or U(a). All others through x vanish by their clock or strict support; the row R₃K=0 forces K_a=0 from (R₃)_a≠0. A possible dirty fifth does not contribute to this earlier row. No rank or normalization of the seven-site evaluation matrix is needed.

In the original coefficient algebra ℚ[q,u]/(D₈(q),u²−2u−1) the polynomial in z given by μ₂(k_z) is **identically zero**. Also D=μ₂(Xk_z) and Y=μ₂(X²k_z) are affine in z with nonzero determinant of their coefficient rows; the program explicitly computes an inverse of this determinant in ℚ(q). Now (H²−ΣH+π)K vanishes on every physical R₂ site, so μ₂(X²k_z)−Σμ₂(Xk_z)+πμ₂(k_z)=0. Hence D=0 is impossible and Σ=Y/D, even if π=0. Set S(X)=DX²−YX+Dπ. In every following R₂ reading with S(H) the additional fifth pair vanishes and the original source reading is zero by S(0)(R₂)_source=Dπ(R₂)_source=0. This is weaker than setting the original source reading to zero.

## Exact individual duplicate-head transfer, without ever solving a split mass

From the primitive scalar R₃ cardinal and the true three-marked products, the only possible early duplicate classes have the [same two original equations previously proved before using k=5 or 6](../sdirk-nine-seven-edge-zero-beta-last-singletons-early-collisions-excluded/README.md#the-five-possible-collisions-and-the-exact-degree-of-each-head-equation):
```
x∈{u,v,t,z}: (c−x)λ μ₃((X−a)U)−μ₄(U)ν(x,a)=0 ;
z=a:         (c−a)λ μ₃((X−x)U)−μ₄(U)ν(x,a)=0 .
```
The first expression has degree at most one in z for fixed u,v,t and at most two for x=z; the second has degree at most one in x. They need only R₃/R₄ supports, identical for k=4. Multiple simultaneous coincidences would obey both equations; both full reductions below instead have exactly one duplicate at every candidate. We do **not** import the earlier k≥5 split-mass or fixed-fifth calibration.

For each candidate discard, only from the rank **test**, both stages with the repeated clock. Their physical weights are not deleted, normalized or declared zero. The five remaining stages are:
* x∈{u,v,t,z}: retain the three other elements of that early four, then c and a.
* z=a: retain u,v,t,c and x. Here U(x)≠0 on every marked fibre, as certified by the single duplicate.

The six early homogeneous A_h,W_h formulas in the [free signed scale proof](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#common-original-inputs-not-the-sixth-singleton-hypothesis) apply to the retained rows with this new S. Explicitly W_h=g_h(h−x)S(h)(R₂)_h and A_h=g_h(h−x)(R₃)_h for retained h≠x. For h∈{u,v,t,z}, h is neither the colliding x nor a, so using B_h(X)=U(X)/(X−h), the only divisions in the marked-sum derivation are by nonzero h−x,c−h,h−a and the distinct four first shifts. The unreconstructed split contributions at a different coincident early node vanish in B_h when their clock is a root; the later x contribution is retained separately via J(x)F₃,x=−U(x), still valid when J(x)=0. In the test for A_h the factors (X−x)(X−a) kill both members at the collision. For W_h first subtract ρ(R₃)_h from the modified R₂ data, with ρ=μ₂(SL₄)/λ; the on-fourth a coefficient vanishes by the true F₄ product regardless of the coincident earlier stage. Then the c,x marked mass sums on F₃ and hF₃ give the same two-term interpolation as in the original construction. Thus none of these five retained stage reads needs either unknown individual R₃ split mass.

Only the z=a case additionally needs the marked row h=x. Put k₀=μ₂(S L₃)−ρμ₃(L₃), k₁=μ₂(S X L₃)−ρμ₃(X L₃). With g=(x−c)(x−a)U(x), write A=g(R₃)_x and W=gS(x)(R₂)_x (no h−x prefactor in this row). The true R₃F₃ product and the two marked difference readings just used yield
```
A = −ν(c,a)J(x),     W = J(x)[−ρν(c,a)+(x−a)(c k₀−k₁)] .
```
Also J(x)(F₃,x−L₃(x))=−U(x)−J(x)L₃(x). In the program the common J(x) in A,W is kept homogeneously, and this last polynomial is used for feature products; all properties are proved on this retained row where U(x)≠0. No evaluation at an indeterminate 0/0 split is used.

## Five genuine rank rows exclude all original π

Let h′=I−h, L=L₂(h′), Δ=S(h). As established in the [free signed-parameter eliminator](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#the-unknown-b-can-be-eliminated-without-dividing-by-it), since B_w(F₃−L₃)∈span(d′,Md′) the four physical columns proportional rowwise to
```
V=[2h′−(h′−4)L]W+3LΔ A,   h′V,   (F₃−L₃)4h′W,   (F₃−L₃)[(h′−4)W−3Δ A]
```
have rank ≤3. Here B_w=diag(b) and the last pair's β′ is unconstrained; the original polynomial expansion gives Γd′=β′V and ΓMd′=h′V without dividing β′. At c and a the same extra early-unit and feature-product clearings are used as in that source; at x use the formulas above. This only uses the argument on the **five retained stages**. It permits any raw b to vanish. Each of the four columns is affine in π, since S,ρ,k₀,k₁,W,Δ are. Each 4×4 minor is therefore of original degree ≤4 in π. A necessary first minor attains degree four with unit leading coefficient in every complete residue fibre; a companion is coprime. One companion genuinely drops to degree three at p=191; it is not the degree/integrality pivot.

For either 191:q=138 or 233:q=35, the original [irreducible degree-eight diagonal](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md) has a full-degree simple root, yielding a place of abstract ℚ(q). The monic first-donor quadratic has two distinct residue roots; both orientations are checked. The three linear, one quadratic, and final linear head polynomials retain their full original leading degrees and split simply at **each** place. Hence all original z,x are algebraic, integral and specialize to one of the enumerated fibres over any extension of that place. The first prefix and calibration constants and the fixed sum Σ=D⁻¹Y have unit denominators at every permitted marked fibre. The original quartic bound and the unit leading reduction make every putative π algebraic and integral as well. Its residue would annihilate both original minors, contradicted by these nonzero final resultants (in the first donor order, cases x=u,v,t,z,z and z=a):
```
191: 20,173,152,104,53,58
233: 158,72,77,93,131,9 .
```
Neither the individual split mass nor any original raw weight, late root or signed scale must be integral or even algebraic for this reduction. Numerical finite field absence is not the transfer argument.

## Checks

`python3 -Bu certify.py` (python-flint 0.9) checks the original coefficient identities and rational field units, every complete component and both donor orders, and the degree-four/full-gcd arithmetic. `python3 -Bu direct.py` (stdlib) reconstructs the strict eight-row prefix for each head at two independently chosen split masses, evaluates its actual F₃,F₄, finds the annihilating feature and samples six distinct split fifth products. Ordinary nine-site terminal cardinals and three trial signed scales recover the four columns; the independent quartic interpolation and raw Sylvesters reproduce every printed value. These generic control grids are not restrictions on the original split mass, π, or β′. `python3 -Bu kernel.py` checks the [finite stock receipts](../../lean/RKCert/ReviewedNative/SDIRK9FourthHeadCollision.lean); `python3 -Bu stock.py LEAN EMPTY_DIR` compiles and separately imports them. The physical derivation is a source proof.
