# A coprime affine reverse numerator and quartic amplitude cannot have a Gaussian terminal clock

At the ten-stage strict SDIRK order-eight floor over a characteristic-zero field, suppose that the first row is the only dirty quadratic stage and the nine nonfirst clocks are pairwise distinct and individually ordinarily active. Take the [actual nine-site numerators](../sdirk-eight-silent-one-nine-site-pade/README.md). If T has degree one and S has degree at most four, then **the physical terminal x=1−γ is not a root of the shifted fourth Legendre polynomial**. For a shared T,S root use the [marked-Gauss exclusion](../sdirk-eight-affine-reverse-marked-gauss-quartic-excluded/README.md); this packet proves the coprime case. If one further ordinary-zero but reverse-live stage is present instead, the same terminal contact is already impossible by the affine multiplier, as explained below. Other nonterminal Gauss contacts, or a method avoiding all Gauss clocks, are not ruled out here. The real stage interval stays 10–11.

## Normalize actual terminal ratios before differentiating at its clock

Set g=γ, L=1−20X+90X²−140X³+70X⁴, W=W(L)=I[(L(X)−L(Y))/(X−Y)]. The genuine quartic S is proportional to L. Normalize h by g³, and normalize the actual reverse weights w by their nonzero terminal w₁₀/b₁₀, so the terminal ratio w/b in **these** units is one. Since S,T are coprime, the genuine affine Q can be scaled so that hᵢQ(cᵢ)=L(cᵢ) on every nonfirst site. No Q(cᵢ) can be zero. The two [physical literal readings](../sdirk-eight-clean-front-universal-fifth-clock/README.md) determine Q from Q(gA)=L(gA)/a, Q(gB)=L(gB)/b. In particular no ordinary coefficient is being set equal to a later weight.

Write T=κQ in these normalized units, κ≠0. The actual affine multiplier ρ is defined by bᵢhᵢ=wᵢρ(cᵢ). The corrected degree-nine nodal identity and terminal calibration are therefore
```
L R − D W = κρ Q²,     R(cᵢ)=D′(cᵢ)bᵢ,    R(x)=κQ(x).
```
Here D is the monic product at all nine nonfirst clocks, R=W(D)+δ, and δ is the unpaid eighth moment. If L(x)=0, then h₁₀=0 and ρ(x)=0. The line ρ is not identically zero, so ρ(X)=t(X−x) with t≠0. This immediately rules out an additional ordinary-zero reverse-live row: that distinct site would be a second zero of ρ.

In the nine-active layout put C=L/(X−x). For the actual ninth clock c=x−gu and k=1+2u−u²≠0, its ratio is k, so t=C(c)/(kQ(c)). At each of the **three other** Gauss roots ξ, cancel ξ−x from the nodal equation to obtain `[D/(X−x)](ξ) W(ξ)=−κt Q(ξ)²`. At x this cancellation would miss the true terminal weight. Differentiating the original identity and using R(x)=κQ(x) gives instead
```
D′(x) W(x) = κ Q(x)[ L′(x)−tQ(x) ].
```
No division by L(x) or by an unproved terminal factor is used.

## Small genuine front and rear fibers

Fix the Gaussian root x, so g=1−x. With the [literal fourth cubic](../sdirk-eight-clean-front-universal-fifth-clock/README.md), the actual fourth root s=c₄/g satisfies
```
S₄(s) = [L(gs)−Q(gs)H₄(s)]/[(s−A)(s−B)] = 0 .
```
Both true gaps are nonzero; the leading degree is at most two in the original field. The actual fifth satisfies the [universal quadratic](../sdirk-eight-clean-front-universal-fifth-clock/README.md), P(g,s,y)=0, y=c₅/g.

The last three individually nonzero weights give the [literal reverse ratios](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#the-rear-fixes-the-diagonal-before-the-literal-head-is-used) 1,k,k at x,c,d=x−g(2−u) for the star geometry and 1,k,−kJ/H at x,c,d=x−2gu for arithmetic, with `H=−2+u+4u²−u³`, `J=2+3u−12u²+4u³`. All three clocks are distinct. Dividing hᵢ by its nonzero difference from x at c,d gives the two original gap polynomials
```
star:       [C(c)Q(d)−C(d)Q(c)] /(u−1),
arithmetic: [H C(d)Q(c)+J C(c)Q(d)] /u .
```
At star the deleted u=1 is the c=d collision; at arithmetic u=0 gives c=x. Original-field symbolic expansion for an arbitrary cubic C and affine Q proves the respective upper degrees **2,5**, not just their observed reductions. No other gap or a root of C is canceled.

## Recover the four Gauss conditions without a pole cancellation

Let G₅ be the monic product at gA,gB,gs,c,d. The last unknowns after the true fifth gy are the two middle clocks, with monic product B₂. For each Gauss ξ set `Vξ=G₅(ξ)W(ξ)(ξ−gy)` and
```
Zξ=−tQ(ξ)²   for ξ≠x,        Zx=Q(x)[L′(x)−tQ(x)] .
```
The four equations Vξ B₂(ξ)=κ Zξ force the four-by-four determinant with rows [Vξ, ξVξ, Zξ, ξ²Vξ] to vanish. Its grade in y is at most three, including the special derivative row. It does not divide by Vξ. Throughout both front orientations and both rear geometries, its fully padded resultant with P is a unit.

At each of 30119 and 30137 both v roots and all four simple x roots are included. Their monic equations 2v²=1 and L(x)=0 have unit leading coefficients. All Q calibrations and other genuine denominators are units in these sections; Q is coprime to L there. The original fourth quadratic and rear degree-two or degree-five polynomial retain full leading coefficients and are squarefree. Each pair of their residue factors is taken in a common extension of degree the lcm of their degrees, including **all** roots of both factors. The y-polynomials have full degrees 2 and 3; their ordinary five-by-five Sylvester determinant is nonzero on every section. Thus all successive original fiber variables can be taken integral at a place above either proof prime, and a characteristic-zero common root would specialize to a contradiction. There are 224 weighted (v,x,head,rear,s,u) sections per place.

Run `python -Bu certify.py`, `python -Bu direct.py` and `python -Bu stock.py LEAN EMPTY_DIRECTORY` with python-flint 0.9.0 and SymPy. The [sibling universal fifth](../sdirk-eight-clean-front-universal-fifth-clock/polynomials.json) and [shared Bézout helper](../sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth/receipt.py) are the only computational source dependencies. The disjoint checks at 15233 and 15289 never use P: the derivative and three simple Gauss equations reconstruct the entire **monic cubic** of missing physical nodes, whose resultant with the uncut literal fifth [h,Yh,τ,Ah] determinant is nonzero in every section. The [portable Init verifier](../../lean/RKCert/ReviewedNative/SDIRK8AffineReverseQuarticTerminalGauss.lean) checks 64 packed Bézout certificates for ordered component norm ledgers. The flag, derivative reduction, field towers and source resultants are not claimed as end-to-end Lean statements.
