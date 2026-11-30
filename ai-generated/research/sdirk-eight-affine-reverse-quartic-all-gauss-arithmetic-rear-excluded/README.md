# No Gauss clock for the affine-reverse quartic: the arithmetic rear and the completed contact join

Over any characteristic-zero field, take a ten-stage strict SDIRK tableau of order at least eight with first as its only nonzero quadratic defect, nine **distinct** nonfirst clocks, and either nine individually active nonfirst weights or eight with a single additional ordinary-silent reverse-live row. If the actual nine-site reverse numerator T is affine of degree one and the amplitude numerator S is quartic, **every physical clock avoids all four roots of the fourth shifted Legendre polynomial**. The [marked T root](../sdirk-eight-affine-reverse-marked-gauss-quartic-excluded/README.md), [coprime terminal contact](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md), and [nonterminal star rear](../sdirk-eight-affine-reverse-quartic-all-gauss-star-rear-excluded/README.md) were treated separately. Below is the nonterminal arithmetic rear with its actual last three weights nonzero. A silent eighth uses the [independent low-reverse-degree theorem](../sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth/README.md), not an illicit ratio. The first clock γ is also not Gauss since its reflection 1−γ is the terminal. This is **not** an exclusion of the Gauss-free affine/quartic sector or of unrestricted width ten; the real stage interval stays 10–11.

## Two physical rear equations and an affine denominator that cancels legitimately

Use the [corrected cardinal normalization](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md). In particular hᵢ=L(cᵢ)/Q(cᵢ), with L=70ℓ₄, Q affine and coprime to L, and T=κQ, κ≠0 in the units w₁₀/b₁₀=1. Put W=W(L). A nonterminal occupied Gauss root ξ necessarily produces the actual multiplier ρ(X)=t(X−ξ), t≠0, and there is no other Gaussian site. The normalized true weights obey `L R−DW=κρQ²`. Set C=L/(X−ξ), g=γ, x=1−g, c=x−gu and d=x−2gu. The actual relative ratios at x,c,d are respectively 1,k,−kJ/H, where k=1+2u−u², H=−2+u+4u²−u³, J=2+3u−12u²+4u³. In this coprime chart no physical w is zero, so the three ratios and their denominators are nonzero. In particular x≠ξ and t=C(x)/Q(x). Q can be replaced below by its explicit nonzero multiple
```
Q̂(X)=b(gB−X)L(gA)+a(X−gA)L(gB)
```
in the two [literal head geometries](../sdirk-eight-clean-front-universal-fifth-clock/README.md). Define the original polynomials
```
A₂=[C(c)Q̂(x)−kC(x)Q̂(c)]/u,
B₅=[H C(d)Q̂(x)+kJ C(x)Q̂(d)]/u,
V₃=[H C(d)+2J C(c)−kJ C(x)]/u².
```
For a cubic C and affine Q̂, these divisions multiply back exactly. The degrees in u are at most 2,5,3. In g the bounds are 8,8,3 because C(z) at an affine clock z has degree ≤3, Q̂(z) has degree ≤5. The actual identity `B₅+2J A₂=uQ̂(x)V₃` comes from Q̂(d)=2Q̂(c)−Q̂(x). Since uQ̂(x)≠0, both noncontact ratios imply V₃=0, with no division by a root of C.

| placement of ξ | genuine two equations | original diagonal grade bound | grade after paying g |
|---|---|---:|---:|
| neither ninth nor eighth | A₂, V₃ | 30 | 29 |
| ninth | c−ξ, B₅ | 13 | 12 |
| eighth | A₂, d−ξ | 10 | 9 |

Take padded resultants in u. The stated bounds follow from the bidegrees in their Sylvester determinants. At g=0, the first pair has the genuine common finite root u=2. In the other two pairs both *top* u-coefficients vanish at g=0, so the first Sylvester column is divisible by g. This pays the factor in the original ring, not by a modular guess about a collision. No additional original diagonal is removed.

## Distinct treatment of the contact placements

The true fourth equation in s=c₄/g is `[L(gs)−Q(gs)H₄(s)]/[(s−A)(s−B)]` from the [physical reconstruction](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md). Its two scalar roots and the [universal fifth test](../sdirk-eight-clean-front-universal-fifth-clock/README.md) both exclude ξ/g at the necessary places. Thus, if ξ was neither ninth nor eighth, it must be sixth or seventh, and the other unspecified middle clock is a single z. With G₆ the product at gA,gB,gs,x,c,d and `Vη=G₆(η)W(η)(η−gy)`, three Gauss values η≠ξ give the dependent rows
```
[Vη, Q(η)², ηVη].
```
The contact factor η−ξ has canceled on both sides there. The resulting at-most-quadratic y equation has no common root with the physical P(g,s,y).

If the contact is a tail peg, let e be the other nonterminal tail peg and r the actual relative ratio at ξ: r=k for ninth and r=−kJ/H for eighth. Its ordinary numerator is R(ξ)=κQ(ξ)/r by its individual weight. The derivative of the original nodal identity at ξ gives the additional, indispensable row
```
D′(ξ)W(ξ)=κQ(ξ)[L′(ξ)/r−tQ(ξ)].
```
Now put G₅ equal to the product at gA,gB,gs,x,e and Vη=G₅(η)W(η)(η−gy). At all four Gauss roots use Zη=−tQ(η)² except Zξ=Q(ξ)[L′(ξ)/r−tQ(ξ)]. The four-by-four determinant with rows [Vη,ηVη,Zη,η²Vη] must vanish by the monic pair of missing sixth/seventh clocks. This cubic in y is coprime to P in both distinct contact layouts. In none of the three cases is division by Vη permitted or needed.

## All finite sections, not just a residue-field search

At 30119 and 30137 the original simple 2v²−1 and L(ξ) completely split. All eight v,ξ pairs and both heads are included per place. The three genuine diagonal projections attain all three full bounds after the single paid g factor, with squarefree reductions. Thus every characteristic-zero diagonal solving one of the true pairs is integral at a valuation above the place. At all factors the original u-equations retain their displayed full u degrees: (2,3), (1,5), (2,1). At least one monic equation can be used for u, and the reduction of the original pair has a unique finite common linear factor; hence every possible original u is represented. All Q, physical ratio, and interpolation denominators are units on these components. The fourth polynomial retains full degree two with simple reduction. Both of its roots are included over each residual diagonal; the true P retains degree two and its degree-two or degree-three nodal partner has nonzero padded resultant. There are 1,600 weighted (v,ξ,head,placement,g,s) sections per prime, namely 2·4·2·2·(29+12+9). This successive unit/monic argument excludes characteristic-zero solutions; it does not infer emptiness merely from the absence of rational roots modulo the proof prime.

Run `python -Bu certify.py`, `python -Bu direct.py`, and `python -Bu stock.py LEAN EMPTY_DIRECTORY` with python-flint 0.9.0 and SymPy. The control at 15233 and 15289 eliminates in **the other direction**: it obtains the gaps first, then the unique diagonal. It retains the u=2 section in the no-tail-contact projection and independently recovers its excluded g=0, rather than forbidding u=2 at a genuine arithmetic rear. It multiplies back the raw tail ratios and, via the [shared independent literal solver](../sdirk-eight-affine-reverse-quartic-all-gauss-star-rear-excluded/literal.py), recovers the full missing pair or triple and rules out the uncut literal fifth determinant. It never uses the primary universal fifth polynomial. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuarticNonterminalGaussArithmetic.lean) verifies 96 component-norm Bézout receipts; tableau extraction and field transfer are source proofs.
