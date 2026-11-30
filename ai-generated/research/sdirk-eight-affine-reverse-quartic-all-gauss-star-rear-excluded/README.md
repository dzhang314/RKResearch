# A coprime affine reverse / quartic amplitude with a star rear has no Gaussian physical clock

At the strict ten-stage order-eight SDIRK floor use the [nine distinct clean nonfirst clock chart](../sdirk-eight-silent-one-nine-site-pade/README.md): only the first physical quadratic defect is nonzero, and either all nine nonfirst ordinary weights are active or one further ordinary-zero row is reverse-live. Suppose T is genuinely affine and S is quartic. The [marked affine root](../sdirk-eight-affine-reverse-marked-gauss-quartic-excluded/README.md) and the [coprime terminal Gauss](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md) were excluded separately. This packet rules out **every other physical Gauss clock when the actual rear is a star** and the eighth, ninth and tenth weights are nonzero. For an extra silent eighth the [separate low-degree eighth theorem](../sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth/README.md) already excludes the whole quartic. Other rear geometries and the no-contact case are not excluded here. There is no unconditional change in 10–11.

## A Gaussian root determines the actual multiplier

Set L=70ℓ₄, W=W(L), g=γ. Normalize the readings so hᵢ=L(cᵢ)/Q(cᵢ), with Q a genuine affine fixed by the two literal readings h(gA)=a, h(gB)=b. Q is coprime to L, hence nonzero at all physical nonfirst nodes. Normalize w by its actual nonzero terminal w₁₀/b₁₀. Then T=κQ and
```
L R−DW=κρQ²,       bᵢhᵢ=wᵢρ(cᵢ),      ρ≠0 affine,
```
with the [actual corrected ordinary numerator and ratio calibrations](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md). At any occupied Gauss root ξ one has h=0 and w≠0, so ρ=t(X−ξ) with t≠0. Conversely, a Gauss root of ρ is occupied because W(ξ)≠0. Thus there cannot be a different Gauss clock. The terminal x=1−g is assumed distinct from ξ. A,B are not contacts because a,b are nonzero. Set Cξ=L/[70(X−ξ)], a monic cubic, and F=Cξ/Q. Our rear clocks are x,c=x−gu,d=x−g(2−u), with ratios 1,k,k, where k=1+2u−u². Here k≠0 and u≠0,1,2; in particular k≠1,2. Ratios use the individual tail weights, not equality of b₈ and b₉.

## Neither of the two earlier rear stages is the contact

Here F(c)=F(d)=kF(x). The monic cubic Cξ−kF(x)Q has roots c,d and r: the sum of the roots of Cξ is 2−ξ, unchanged by subtracting an affine polynomial, so r=4g−ξ. At x its value is (1−k)Cξ(x); also (x−c)(x−d)=g²(k−1). Hence
```
B₃(g)=Cξ(1−g)+g²(1+ξ−5g)=0.
```
Since Q(r)=0 would require Cξ(r)=0 and contradict coprimality, `k=Cξ(r)Q(x)/(Q(r)Cξ(x))` is determined. The two rear nodes give the actual symmetric quadratic `(X−(x−g))²−g²(2−k)`; neither their order nor a square-root selection is used in the remaining nodal equations.

**At the star head this case is impossible by an original identity alone.** For the reflected Gauss root ξ*=1−ξ and the actual star constants A=2+2v,B=2−2v,2v²=1,a=(A−1)/2,b=(B−1)/2,
```
b Cξ*(gA)−a Cξ*(gB) = 2v B₃(g).
```
The literal interpolation of Q then yields Q(ξ*)=0: explicitly its numerator at ξ* is a nonzero scalar times (gA−ξ*)(gB−ξ*) times the left hand side. But Q,L are coprime. No modular gcd is used to discard this branch.

At the arithmetic head retain the entire cubic. The fourth s satisfies the same [two-tap physical quadratic](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md); its value differs from ξ/g. The [true fifth P](../sdirk-eight-clean-front-universal-fifth-clock/README.md) is nonzero at ξ/g on every residual fourth. The mark can therefore be only physical six or seven, leaving y=c₅/g and one other unknown z. Let G₆ be the product at gA,gB,gs,x,c,d, including c,d symmetrically. At the three Gauss roots η other than ξ, cancel the true difference η−ξ on both sides of the nodal identity. The resulting necessary determinant is quadratic in y, with rows [Vη,Q(η)²,ηVη], Vη=G₆(η)W(η)(η−gy). No factor of G₆(η) is canceled. This nodal polynomial and P are coprime on all six (g,s) sections per ξ,v.

## Eighth or ninth is the contact, separately from the cubic above

The two star ratios are both k, so relabeling c,d in these *symmetric scalar equations* loses no physical orientation. Write d′=2(x−g)−ξ for the other clock and K=g²+2g(x−ξ)−(x−ξ)²=g²k. Let
```
Q̂(X)=b(gB−X)L(gA)+a(X−gA)L(gB),
```
the normalization by the known nonzero factor gab(B−A). Since F(d′)=kF(x), the original numerator `g² Cξ(d′)Q̂(x)−K Cξ(x)Q̂(d′)` must vanish. It exactly divides by x−2g−ξ=d′−x, a physically forbidden clock collision. The resulting diagonal has degree **nine**, verified in the original polynomial ring for each head.

The remaining fourth uses its true quadratic. At the contact the ratio is k, not one. Thus with t=70F(x)=h(x)/(x−ξ), the scalar identity differentiated at ξ gives
```
D′(ξ)W(ξ)=κQ(ξ)[L′(ξ)/k−tQ(ξ)].
```
Let G₅ be the monic product at gA,gB,gs,x,d′ and set Vη=G₅(η)W(η)(η−gy). At the other Gauss nodes use Zη=−tQ(η)², and at ξ use Zξ=Q(ξ)[L′(ξ)/k−tQ(ξ)]. The four rows [Vη,ηVη,Zη,η²Vη] must be dependent by the monic quadratic of the missing sixth and seventh clocks. This cubic in y is coprime to the true P on all 18 (g,s) sections per head,ξ,v.

## Field transfer and reconstruction

Both 30119 and 30137 split the two simple v values and four simple ξ values. The original cubic/ninth-degree polynomials are squarefree of full degree at every applicable residue. All required source denominators and excluded Q poles are units on all their irreducible components, including Q(r) on the trace branch. Both actual fourth quadratics retain full degree; the true quadratic fifth and its nodal degree-two or degree-three partner retain full degree and nonzero padded resultant. Thus a characteristic-zero solution yields integral g,s,y successively in a place above either prime and would contradict the corresponding common-root obstruction. The implicit order of c,d in the trace branch cannot obstruct transfer: their monic quadratic is integral and the subsequent equations are symmetric in them. There are 336 finite (v,ξ,head,placement,g,s) sections per prime, excluding the structurally impossible star/star trace.

With python-flint 0.9.0 and SymPy, run `python -Bu certify.py`, `python -Bu direct.py`, and `python -Bu stock.py LEAN EMPTY_DIRECTORY`. The independent direct control at 15233 and 15289 multiplies back the full monic cubic with c,d,r at every trace diagonal; it then solves the three or four original Gauss equations for the missing pair or triple, without using P. The literal, uncut physical fifth determinant after substitution of L/Q is a unit modulo that recovered nodal polynomial. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuarticNonterminalGaussStar.lean) checks 48 small norm-ledger Bézout certificates. The original identities, branch coverage, and tableau deductions are source-level proofs.
