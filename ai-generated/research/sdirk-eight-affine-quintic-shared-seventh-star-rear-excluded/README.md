# An occupied affine/quintic seventh root is impossible on the star rear

Characteristic zero, strict ten-stage SDIRK of order at least eight, only the first quadratic defect nonzero, all nine nonfirst physical clocks distinct. The ordinary support is either all nine nonfirst rows or eight with one additional ordinarily silent, reverse-live site. Suppose the genuine affine reverse numerator T and genuine quintic mixed numerator S share their root β. **The actual seventh cannot be β on an ordinary star rear**, for either chronological front or either orientation of the star tail. This concerns a marked seventh, not a sixth, an arithmetic rear, coprime quintics or the unrestricted width-ten problem. The real stage interval remains 10–11.

The [shared-root and original moment bridge](../sdirk-eight-affine-quintic-smooth-profile-excluded/README.md) gives true ω₇=h₇=0, b₇≠0 and a continued quartic with value nonzero at β. The [separate marked Gaussian proof](../sdirk-eight-affine-quintic-shared-gauss-excluded/README.md) gives L(β)≠0 for monic L=ℓ₄. If physical eight itself is ordinary-silent/reverse-live the [actual silent-eighth theorem](../sdirk-eight-low-reverse-degree-mixed-quintic-entire-eighth/README.md) applies instead; the present two real or abstract clock orders are both for a genuinely ordinary eighth.

## Fixed marked clock, free star orientation

Use x=1−g for physical ten, c=x−gh for nine and d=x−g(2−h) for eight, g=γ. The individual ω/b ratios are 1,k,k, k=1+2h−h². The [true seventh homogeneous backward mask](../sdirk-eight-affine-reverse-gauss-free-star-star-excluded/README.md#independent-homogeneous-mask-at-the-actual-reverse-fourth-physical-seventh) is
```
[5k+4−(k+4)Y]ω₇=k(Y³−9Y²+18Y−6)b₇,       Y=(1−β)/g.
```
Here b₇≠0 and k≠0, so Y satisfies that monic cubic, giving β=1−gY. This does not fix h. The cubic has no rational root and cannot acquire one in the quadratic head field Q(v), 2v²=1; [original.py](original.py) works in the original degree-six field of v,Y. The two literal heads use A=2+2v and B=2−2v,m=0 or B=3+4v,m=(1+6v)/2, with a=(A−1)/2,b=(B−1−m)/2. Put K=K₃(·,β) and, as in the [genuine head calibration](../sdirk-eight-affine-quintic-shared-fourth-excluded/README.md), define Δ=L(gA)K(gB)−L(gB)K(gA), cL=aK(gB)−bK(gA), cK=bL(gA)−aL(gB), C=cL L+cK K. A physical rank loss would force cL=cK=0; their genuine g grades 6,4 are preserved and coprime in all degree-six reduction embeddings at both proof primes. The proper continuation is C/Δ, with all Δ,cL,cK nonzero. The unmarked true fourth gives
```
E(g,s)=[C(gs)−ΔH₄(s)]/[g(s−A)(s−B)]=0,      s=c₄/g ,
```
an exact polynomial of bidegree (9,2) in (g,s).

## A three-anchor cubic without division by a terminal amplitude

Use the [corrected nodal quartic](../sdirk-eight-affine-quintic-shared-eighth-excluded/README.md#four-true-readings-of-a-second-quartic-including-zero-terminal-amplitudes). Write Q=(X−β)L, D₈ the eight nonmark sites, and ρ the affine line scaled so that ρ(x)=C(x), kρ(c)=C(c), kρ(d)=C(d). The quartic V satisfies C V−ρQ proportional to D₈. At c,d its individual cardinal values are exactly Q/k and at x precisely Q(x), with **no** C(x),C(c),C(d) denominator. At the two front anchors t=gA,gB, V(t)=ρ(t)Q(t)/C(t); their true C-values equal Δa and Δb, both nonzero.

Put B₂=(X−c)(X−d)=X²−σX+π with σ=2(x−g). Since C−kρ vanishes at c,d, C−kρ=B₂D₂, where D₂ is quadratic with leading c₄=[X⁴]C=cL and linear coefficient c₃+c₄σ. At x one has B₂(x)=g²(k−1)≠0 because x,c,d are distinct. Hence
```
R₂(X)=g²D₂(X)=g²(X−x)[c₄(X+x+σ)+c₃]−C(x).
```
Likewise kV=Q−B₂H₃ for a **monic cubic** H₃: Q is monic degree five, kV has degree at most four. Evaluating at x and using the *individual* V(x)=Q(x) gives g²H₃(x)=−Q(x), also when C(x)=0. At t=gA,gB, substitute the preceding values to get g²H₃(t)=Q(t)R₂(t)/C(t); both B₂(t) factors canceled here are physical nonfirst clock gaps. Thus g²H₃ is determined by its leading coefficient g² and its values at the three distinct t=gA,gB,x. No gap orientation or root extraction was used.

Indeed k(CV−ρQ)=B₂[D₂Q−C H₃]. After removing B₂ the six genuine remaining nodal factors are at gA,gB,x and the actual fourth, fifth, sixth. Therefore the computed polynomial
```
N₃(X)=[R₂(X)Q(X)−C(X)g²H₃(X)]/[(X−gA)(X−gB)(X−x)]
```
is, up to nonzero scale, the product at physical four, five, six. The source first clears the paid Δ times the three-anchor Vandermonde; the result has the three stated factors as original exact polynomials. It then divides the residual cubic by its original common scalar cK(x−gA)(x−gB), each factor physically nonzero. Both heads give (X,g) degrees (3,16). In particular this construction did not identify an ordinary mark with another stage or assume unequal first/nonfirst clocks.

## Fourth and fifth contradiction on every section

The padded original Res_s(E(g,s),N₃(gs)) has g-degree **65** for both heads; an actual finite fourth common to the original parents forces this resultant to vanish independently of specialized leaders. For star the source divides it exactly by g³(Δ/g)²cL L(β), leaving degree **34**. For arithmetic the exact cut is g³(Δ/g)²cL only, leaving degree **38**. There is no presumed Gaussian divisor on arithmetic; all of its 38 candidates are retained. Original-field divisions use number-field norm cofactors and verify remultiplication.

At each of 20353 and 28921 every root of each monic v,Y parent is simple and lies in the prime field. Their full set of six embeddings is tested. All rational denominators are units at the proof places, and the g projections retain full original degrees with simple roots. Thus any true g is integral above the selected place. The genuine parents retain s-degrees 2,3 on every residue section and have a common **linear** gcd; every true s is integral and has that unique residue. The remaining two clocks are given by the original missing quadratic N₃(gy)/(y−s), after putting in the true s; the distinctness of fourth and fifth pays that physical removal and its leading coefficient is a unit. A true fifth is also subject to the [universal clean-fifth law](../sdirk-eight-clean-front-universal-fifth-clock/README.md) P(g,s,y)=0. Both quadratics retain degree two, with unit gcd on every field. Thus the actual fifth cannot exist. The counts per proof prime are 6·(34+38)=432 base diagonals over the two front phases, or 864 degree-weighted remaining fifth candidates. Neither orientation of h was excluded or assumed: the contradiction was obtained before solving it.

With python-flint 0.9.0 run `python -Bu certify.py`, `python -Bu direct.py`, `python -Bu stock.py LEAN EMPTY_DIRECTORY`. At disjoint 3121,4919, [direct.py](direct.py) reconstructs π by the true symmetric quartic divided difference and independently obtains ρ and V mod B₂ from polynomial remainders. It then interpolates the missing degree-two correction to V at the three actual single anchors, rather than using H₃ or R₂. It audits common scalar and denominator factors against the physical source guards; both 34/38 projections recur. Instead of the universal quadratic, it rejects each remaining candidate by the two actual clean rank minors of stages 2–5, using the literal three predecessor taps and smooth true fifth. The [public stock module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticSharedSeventhStarRear.lean) checks 24 finite norm Bézout receipts, with separate external public-import consumers. Physical extraction and original-field degree/integrality claims are source level.
