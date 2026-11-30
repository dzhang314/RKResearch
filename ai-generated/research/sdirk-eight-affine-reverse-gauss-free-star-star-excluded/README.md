# The entire literal star/star geometry is impossible for a genuine affine T and quartic S

Let a strict ten-stage SDIRK tableau of order at least eight over a characteristic-zero field have the first as its only nonzero quadratic defect and nine pairwise distinct nonfirst clocks. In the [nine-site chart](../sdirk-eight-silent-one-nine-site-pade/README.md) suppose the true T has degree one and deg S≤4 (therefore S is proportional to the fourth shifted Legendre polynomial). **The actual forward and reverse openers cannot both be stars.**

* **Nine individually nonzero nonfirst ordinary weights:** this proof closes the previously remaining Gauss-free star/star branch; the [shared T-root](../sdirk-eight-affine-reverse-marked-gauss-quartic-excluded/README.md) and [ordinary Gauss contacts](../sdirk-eight-affine-reverse-quartic-all-gauss-star-rear-excluded/README.md) were excluded separately.
* **Eight with a unique additional ordinary-zero, reverse-live stage:** when b₈≠0 the same argument applies, including an actual silent physical seventh. An additional silent eighth instead uses the [separate low-degree quartic theorem](../sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth/README.md); its w₈/b₈ is never formed. No assertion is made about an extra reverse-silent coordinate.

The proof below assumes the other results only to know Q,L are coprime and all physical nonfirst clocks avoid the Gauss nodes. It does not rule out a different literal head or rear, quadratic T, quintic S, repeated nonfirst clocks, or width ten altogether. The unconditional real interval remains 10–11.

## Physical star front, including both chronological orientations

Use g=γ, L(X)=1−20X+90X²−140X³+70X⁴, W=W(L) and y=c₅/g,s=c₄/g. The first two clean normalized clocks A,B are the two roots of Y²−4Y+2 and their readings are (Y−1)/2. The [literal clean-front theorem](../sdirk-eight-clean-front-universal-fifth-clock/README.md) gives `H₄(s)=−J(s)/8`, J(Y)=Y³−9Y²+18Y−6, and the two possible fifth laws
```
2y=3s−1       or       F(g)(y+s)=E(g),
F=1680g⁴−840g³+180g²−20g+1,  E=6720g⁴−4200g³+1080g²−140g+8 .
```
F and E have no common root. Only the second law requires division by F, nonzero on that law in any characteristic-zero field.

Let q(Y) be the affine interpolant of L(gY)/H at A,B. Since (Y−1)(Y−3)=1 modulo Y²−4Y+2, q is exactly the remainder of 2(Y−3)L(gY). In the executable use Q(X)=gq(X/g), so h=L/Q is the true normalized cubic reading up to the same global factor 1/g. This factor changes only the unknown common scale and the affine line below. The true fourth requires
```
D₄(g,s)=[8L(gs)+q(s)J(s)]/(s²−4s+2)=0 ;
```
the denominator is the pair of genuine, nonzero fourth gaps. D₄ is quadratic in s (possibly with specialized degree drop). The whole front is symmetric in the unordered pair of the two possible A,B: the literal H and its fifth laws, not a guessed reorder of an arbitrary physical tableau, establish this symmetry.

## Eighth and ninth as a symmetric pair; why their denominator cannot vanish

Normalize reverse weights to ω=−w/γ² so ω₁₀=b₁₀. Write x=1−g, c=x−gu, d=x−g(2−u), k=1+2u−u². Their individual ω/b ratios are 1,k,k, with k≠0, u≠0,1,2. As [normalized in the nodal theorem](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md), bᵢhᵢ=ωᵢρ(cᵢ) for an affine ρ and `L R−D W=κρ Q²` for a nonzero scale κ. Here D is the monic nodal polynomial of the nine actual sites. Set σ=2(x−g) and B(X)=X²−σX+π=(X−c)(X−d). Thus k=1+B(x)/g². The true line ρ₀=kρ is the secant of h at c,d, with ρ₀(x)=kh(x). If the actual affine Q has slope l, its secant is obtained by reducing L(X)Q(σ−X) modulo B and dividing by the scalar `Q(c)Q(d)`. The latter is nonzero. Clearing the terminal secant equality gives a polynomial in π that exactly divides by B(x), a nonzero true gap product. The remaining original equation is affine in π.

There is **no lost physical slope** at this step. Write Q=l(X−β), L=(X−β)C₃+L(β). Then L(β)≠0 by coprimality; β≠x,c,d by physical nonvanishing. The divided star collinearity of h, computed separately on its cubic and reciprocal parts, says
```
A₀=−2C₃(x)−g²C₃″(x)+(2/3)g³C₃‴(x)−2L(β)/(x−β),
A₀ (x−β)(c−β)(d−β)=2g²L(β).
```
Since the right side is nonzero, A₀≠0 and the product (c−β)(d−β)=π−βσ+β² is uniquely determined by a true linear equation of nonzero slope. This is the same cleared star relation up to a nonzero factor. Reduce its solution to π=N/Dπ, with deg Dπ=12. Every common numerator/denominator content removed in this computation is nonzero at a physical point because it divides the original nonzero required denominator. The source likewise reduces the numerator R₁ and denominator Dρ of the secant ρ₀ and the numerator/denominator of k. Their starting denominators are products of g, Dπ and Q(c)Q(d), all paid. This argument includes both possible physical orders of c,d without choosing a square root.

## Independent homogeneous mask at the actual reverse fourth (physical seventh)

This reduction is valid without dividing by b₇. The [actual reverse spaces](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md) have dim Z₃=2 and the ordinary first-adjoint identity bᵀA=bᵀ(1−C). In this paragraph C=diag(c), N=A−gI. For a target i in the terminal four put Y=(1−cᵢ)/g and let pⱼ=bⱼaⱼᵢ/g be the strict successor feed at j>i, with normalized backward clock Yⱼ. At i=7 the three donors all have defined individual ratios rⱼ=ωⱼ/bⱼ. The actual rows give:
```
Σpⱼ       =(Y−1)bᵢ,
ΣpⱼYⱼ     =(Y²/2−Y)bᵢ+ωᵢ/2,
k Σpⱼrⱼ   =(Y−1)ωᵢ,
ΣpⱼYⱼ²    =(Y³/3−Y²)bᵢ+2ωᵢ/3+(1+k)Σpⱼrⱼ/3.
```
For the second identity use w=bᵀ(CA−AC−A²), giving 2 bᵀCA=w+bᵀ(1−C²). For the third, ωN/g and the coordinate row ω(Y−1) are pure in Z₃ and vanish at the terminal; at physical nine they read respectively ub₉ and ukb₉. Independence of ω,ωN/g at ten,nine is paid by ub₉ and ω₁₀≠0. For the fourth, the row bᵀ(1−C)²A/g³−bᵀ(1−C)³/(3g³) is also in Z₃ by the adjoint polynomial primitive. At ten it reads 2b₁₀/3; at nine, after subtracting 2ω/3, it reads (1+k)ub₉/3 using k=1+2u−u². So it equals (2/3)ω+(1+k)ωN/(3g) globally. These derivations involve no inverse of the full diagonal weight matrix.

At the three star donor clocks 1,1+u,3−u the values 1,k,k are exactly −Yⱼ²+4Yⱼ−2. Combining the four lines above yields
```
[5k+4−(k+4)Y] ω₇ = k J(Y) b₇ .
```
For X=c₇ use b₇L(X)=ω₇Q(X)ρ(X) and **ω₇≠0**, which is ensured by T proportional to physical Q and Q(c₇)≠0. This gives
```
[5k+4−(k+4)Y]L(X) − J(Y)Q(X)ρ₀(X) = 0,      Y=(1−X)/g.
```
It remains necessary if b₇=0, J(Y)=0 or the slope coefficient vanishes. The source clears only paid denominators, then verifies division by (X−x)B(X) in the original field to leave the quadratic M₂(X). The cleared polynomial quotient uses the scaled tail factor DπB; its full common scalar content is **exactly** a nonzero rational multiple of g²Dπ⁴. Since c₇ is different from each of x,c,d, no unearned root or content is canceled.

## Original rational projections and certificate

For the seven known sites gA,gB,gs,gy,x,c,d let G₇ be the corresponding polynomial (scaled by the already paid denominators). The other two form a monic quadratic H₂, with c₇ one of its roots. At the four Gauss nodes the corrected nodal equation requires
```
G₇ W H₂ proportional to ρ₀ Q²  (mod L).
```
The multiplication matrix of G₇W on Q[X]/(L) specialized at the tableau is invertible since W is a unit there and all seven physical clocks avoid L. The four Cramer numerators C₀,C₁,C₂,C₃ of the quotient on the monomial basis have a nonzero specialization as a vector: ρ₀ is a nonzero affine (indeed h(x)≠0) and Q is a unit. Therefore their shared polynomial content of g-degree 68 **cannot vanish** on the physical locus, and may be removed. The two separate necessary conditions are C₃=0 and `Res_X(C₀+C₁X+C₂X²,M₂)=0`. This padded quadratic resultant is necessary even if a trial leading coefficient drops. Neither D₄ nor its specialized leading coefficient is divided from these constraints.

Project each condition against D₄ in s in **Q[g]**, separately for each true fifth law:

| fifth law | two original diagonal degrees | exact gcd degree | all possible common support |
|---|---:|---:|---|
| 2y=3s−1 | 48,120 | 12 | Res_X(L,Q)=0 |
| F(y+s)=E | 72,168 | 48 | Res_X(L,Q)=0 or F=0 |

The first support is already forbidden by genuine coprimality; F=0 is impossible on the *second* law by coprimality of F,E. [original.py](original.py) performs the true rational determinants, exact gcd, factor removal, and multiplication checks. Thus there is no characteristic-zero star/star solution: no finite-field lifting argument is needed for the main result.

With python-flint 0.9.0 and SymPy run `python -Bu certify.py`, `python -Bu direct.py`, and `python -Bu stock.py LEAN EMPTY_DIRECTORY`. The independent calculation uses the separated-pole expression above to recover the rear quadratic, computes the secant from the reciprocal and cubic explicitly, and reconstructs the four individual Gauss readings at 15233 and 15289 by Lagrange interpolation instead of the multiplication matrix. The [portable stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuarticGaussFreeStarStar.lean) checks four full reduced diagonal Bézout receipts at two other places; the original rational and tableau proof is contained in source and the argument above, not claimed as an end-to-end Lean tableau theorem.
