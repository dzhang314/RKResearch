# A shared root of true affine T and quintic S cannot be the actual eighth stage

In the characteristic-zero [nine-site chart](../sdirk-eight-silent-one-nine-site-pade/README.md) take strict ten-stage SDIRK of order at least eight, with only its first quadratic defect nonzero and nine distinct nonfirst clocks. Among the nine either all are individually ordinarily active, or eight are and the remaining ordinary-silent stage is reverse-live. Suppose the true reverse numerator T has degree one and true S has degree five. **A common root β cannot be the eighth clock**. If β were ordinarily silent it could not be a root of T because the additional silent row is reverse-live. If occupied at eight it has b₈≠0 but w₈=h₈=0. This is an actual zero *reverse* read, not the previously studied silent ordinary eighth.

A [shared Gaussian β has already been excluded](../sdirk-eight-affine-quintic-shared-gauss-excluded/README.md), including its separate original-field eighth norm. Here β is not Gaussian. The other possible shared-root positions 4–7 are not closed by this packet. There is no change to the real 10–11 interval.

## Normalization and actual head calibration

Write x=c₁₀=1−g, c=c₉=x−gu. The last three ordinary weights are nonzero. The star rear has nonzero eighth ratio k; only the arithmetic rear can have zero eighth ratio, so
```
J=4u³−12u²+3u+2=0,  β=c₈=x−2gu,  k=1+2u−u²,  H=−2+u+4u²−u³ .
```
The [literal reverse law](../sdirk-eight-affine-reverse-gauss-free-star-arithmetic-excluded/README.md#two-literal-ends-and-the-physical-seventh) gives relative normalized ratios 1,k,−kJ/H, with g,u,k,H nonzero. The unreduced arithmetic for the two front orientations is in K=Q(v,u), 2v²=1. The cubic J has no rational root and cannot gain a root in a quadratic field, so this is the full degree-six original field. No special real root or rational prime substitutes for K.

Let L=ℓ₄ be monic and K₃(X,β) the rational reproducing kernel. At all eight **unmarked** clocks the normalized reading is a genuine quartic with both L and K₃ components nonzero. This comes from the [actual marked moment identity](../sdirk-eight-affine-quintic-smooth-profile-excluded/README.md#the-genuine-shared-root-and-its-zeroth-moment), not from setting h₈ to its smooth continuation. At β the true reading is 0 while the continued quartic is nonzero. Let A,B and a,b be the literal normalized second/third clocks and their nonzero readings. Write Lₐ=L(gA), Kₐ=K₃(gA,β) and similarly at B, and define
```
Δ=LₐKᵦ−LᵦKₐ,   cL=aKᵦ−bKₐ,   cK=bLₐ−aLᵦ,
C(X)=cL·L(X)+cK·K₃(X,β).
```
There is no lost physical head slope: if Δ=0 the actual calibration forces both cL=cK=0, whereas the two original g-polynomials of degrees 6,4 are coprime (each full-degree proof specialization is checked). Thus the true unmarked h=C/Δ, and cL,cK are nonzero by the genuine monic/marked shape. At s=c₄/g the actual smooth head gives D₄=[C(gs)−ΔH₄(s)]/[(s−A)(s−B)]=0; the fourth is not the mark and its two gaps are paid. Write y=c₅/g and use the [universal quadratic P(g,s,y)](../sdirk-eight-clean-front-universal-fifth-clock/README.md) for the actual fifth.

## Four true readings of a second quartic, including zero terminal amplitudes

Normalize the reverse row ω so ω₁₀=b₁₀. Its nodal polynomial on the nine sites is t(X−β), t≠0. Write D=(X−β)D₈, with D₈ monic and all eight unmarked sites simple. At each unmarked real or complex clock z one has the literal identity **D₈′(z)ωᵢ=t**. The affine multiplier for the C scale is ρ_C=r/e, where
```
r(X)=k(X−c)C(x)+(x−X)C(c),   e=k(x−c)≠0 .
```
This uses ω/b=1,k at the individual terminal/ninth stages. It never divides by C(x) or C(c).

Put S₀=(X−β)C and B₀=S₀W(L)−LW(S₀). The kernel identity shows S₀=P₁L+ηℓ₃ with η proportional to −cK L(β)≠0, so B₀=η/2800≠0. The corrected original nodal equation in this scale is S₀ R−D W(S₀)=tρ_C(X−β)². Multiply it by L and form the Wronskian identity, then cancel the **polynomial** X−β:
```
B₀D₈=C R₄+(t/e)F,    R₄=D W(L)−L R,    F(X)=r(X)(X−β)L(X).
```
Here R=W(D)+δ is the actual corrected ordinary numerator, including the original precision-eight correction. From the identity R₄ has exact degree four (C quartic, F of degree at most six, D₈ monic of degree eight).

At gA,gB the ratios F/C may be used because C(gA)=aΔ and C(gB)=bΔ. At the terminal/ninth, even if C(x) or C(c) vanishes, use **R₄(z)=−L(z)bᵢD′(z)=−t(z−β)L(z)/(ωᵢ/bᵢ)**. Hence the four values of the cubic interpolant V₃ through −eR₄/t there are
```
F(gA)/(aΔ), F(gB)/(bΔ), e(x−β)L(x), (e/k)(c−β)L(c).
```
The unique V₃ divides only Δ and four-peg Vandermonde gaps, all nonzero. This physical cardinal step is essential; cancelling a possible zero value C(x) or C(c) from just C R₄+(t/e)F=0 at that site would not be valid.

Set G₄=(X−gA)(X−gB)(X−x)(X−c), J₃=(C V₃−F)/G₄. The numerator vanishes identically at its four named pegs. The exact source uses the cleared Vandermonde interpolant; the extra common scalar divided from its numerator is exactly the displayed computed factor cK·Vandermonde/g (up to the irrelevant choice of ordering). Its division multiplies back in K and it is physically nonzero. Since R₄+(t/e)V₃=h₀G₄ for some h₀≠0, the true D₈/G₄ is a nonzero scale of h₀C−(t/e)J₃. At the actual fourth this yields a missing three-clock polynomial
```
B₃(X)=[C(X)J₃(gs)−C(gs)J₃(X)]/(X−gs)
```
which vanishes at the actual fifth, sixth and seventh. No inverse of C(gs) or J₃(gs) is used; if both vanish the necessary polynomial is simply zero. Dividing J₃ by an already-paid g-dependent scalar just rescales B₃.

## The marked eighth is not a root removed from the seventh mask

Use the [homogeneous arithmetic donor mask](../sdirk-eight-affine-reverse-gauss-free-star-arithmetic-excluded/README.md#two-literal-ends-and-the-physical-seventh) W₁ω₇=kV₃* b₇ with Y=(1−X)/g, where V₃* denotes the cubic in Y from the three donors and is unrelated to the preceding interpolant. Its donor readings are 1,k,0 because J(u)=0. At the **unmarked** seventh, bC=ωρ_C continues to hold even if the seventh is ordinarily silent; here ω≠0 since T has only the eighth root. Thus W₁ C−kV₃*ρ_C vanishes at the seventh. After multiplication by g³e the original polynomial divides by (X−x)(X−c). Its quotient M₃ is cubic. **Do not divide by X−β**: at the eighth the true h is zero but C(β)≠0.

Consequently both Res_y(P,B₃(gy)) and Res_X(B₃,M₃) vanish at the physical g,s. Their original (g,s)-grades are (68,12) and (111,9), while D₄ has (10,2). Projecting separately against D₄ in s gives α,τ of actual original degrees **256,312** for both heads. These are padded resultants: a finite common root implies vanishing even at an original leading-coefficient drop. [original.py](original.py) computes the small Sylvester determinants in K, then the original quadratic pseudoremainder identity and every exact division, by rational norm cofactors in the sextic field. It never divides a specialized tableau value of a projection leading coefficient.

| front | original exact powers divided from α: g, Δ/g, cL, L(β) | retained deg α | unchanged deg τ |
|---|---|---:|---:|
| star | 24,4,4,2 | 164 | 312 |
| arithmetic | 21,4,3,0 | 181 | 312 |

The four divisor polynomials have g-degrees 1,9,6,4 and are all nonzero on this actual chart. All divisions multiply back before reduction. At both 20353 and 28921 both v and all three u roots are included; rational denominators are units and every original retained degree and the full 312 are preserved. The retained α and τ are coprime at each place, with explicit Bézout receipts for α and τ mod α. Therefore their original scalar Sylvester resultant is nonzero in K: no characteristic-zero physical g is possible. The separate cL,cK calibration test also retains both full original degrees.

With python-flint 0.9.0 run `python -Bu certify.py`, `python -Bu direct.py`, and `python -Bu stock.py LEAN EMPTY_DIRECTORY`. Outside this packet the generator reads only the universal fifth coefficients and the small shared Bézout helper. The direct solver instead constructs one literal five-row Cramer system for the monic degree-eight polynomial from gA,gB,gs,x,c, solving the three donor interpolation values afresh. Its common Cramer content is checked against the product of known nonzero gaps and calibration guards before division. The disjoint split primes 15217 and 15263 reproduce full grades and complete common support. As a transparent negative control, at 15121 the star and u=1762 have an extra degree-two reduced common factor under both v embeddings. This lone reduction is *not* used for an exclusion; the primary proof places and the two disjoint direct places have no such factor. The [public stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticSharedEighth.lean) checks 24 complete retained diagonal Bézout receipts, not an end-to-end tableau theorem.
