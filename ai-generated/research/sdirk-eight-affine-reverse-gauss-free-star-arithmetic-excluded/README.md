# A star front and arithmetic rear are impossible for the affine reverse numerator and quartic amplitude

Over any characteristic-zero field consider a strict ten-stage SDIRK tableau of order at least eight, with first as its only nonzero quadratic defect and nine distinct nonfirst physical clocks. Assume the true nine-site T is of degree one and S has degree at most four, hence is proportional to the fourth shifted Legendre polynomial L. **The literal star-front/arithmetic-rear geometry is impossible.** This applies separately to nine individually active nonfirst weights, and to eight individually active with one additional ordinary-silent, reverse-live coordinate. For the latter case a silent eighth is already excluded by the [separate quartic theorem](../sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth/README.md); otherwise the actual last three ordinary weights are nonzero. A silent seventh is allowed below. No zero individual weight is inverted.

The [marked T-root exclusion](../sdirk-eight-affine-reverse-marked-gauss-quartic-excluded/README.md) and [all Gauss contacts](../sdirk-eight-affine-reverse-quartic-all-gauss-arithmetic-rear-excluded/README.md) reduce this geometry to coprime affine Q and quartic L, with L and Q individually nonzero at every physical nonfirst clock. The key exceptional step is an **exact gcd in each original number field**, followed by an explicit polynomial divisibility test, not a decision based on a shared factor after reduction. Together with the [star-rear results](../sdirk-eight-affine-reverse-gauss-free-arithmetic-star-excluded/README.md), this leaves the arithmetic-front/arithmetic-rear geometry in this sector. It is not an unrestricted ten-stage exclusion; the real stage interval remains 10–11.

## Two literal ends and the physical seventh

Write g=γ, L(X)=1−20X+90X²−140X³+70X⁴, s=c₄/g and y=c₅/g. Use the [physical star calibration](../sdirk-eight-affine-reverse-gauss-free-star-star-excluded/README.md#physical-star-front-including-both-chronological-orientations): q(Y) is the remainder of 2(Y−3)L(gY) modulo Y²−4Y+2, Q(X)=gq(X/g), and D₄=[8L(gs)+q(s)(s³−9s²+18s−6)]/(s²−4s+2) is the true fourth quadratic. The [universal fifth theorem](../sdirk-eight-clean-front-universal-fifth-clock/README.md) gives 2y=3s−1 or F(y+s)=E, with F=1680g⁴−840g³+180g²−20g+1 and E=6720g⁴−4200g³+1080g²−140g+8. On the second law F is nonzero because F,E are coprime. The two forward orientations are included without reordering an arbitrary tableau.

For the arithmetic rear write x=1−g, c=x−gu, d=x−2gu, in execution order ten, nine, eight. At these three coordinates the actual normalized reverse-to-ordinary ratios are 1,k,−kJ/H, where
```
k=1+2u−u²,   H=−2+u+4u²−u³,   J=2+3u−12u²+4u³ .
```
Here g,u,k,H,J are individually nonzero: g is the strict diagonal, u=0 identifies x,c, and the physical arithmetic ratio law and the three nonzero individual ratios supply k,H,J (see [actual rear derivation](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#the-rear-fixes-the-diagonal-before-the-literal-head-is-used)). With h=L/Q and b h=ωρ the line ρ is fixed by x and c:
```
ρ(X)=[k(X−c)L(x)Q(c)+(x−X)L(c)Q(x)]/[k(x−c)Q(x)Q(c)] .
U(g,u)=[H L(d)Q(c)Q(x)+2J L(c)Q(d)Q(x)−kJ L(x)Q(d)Q(c)]/u² = 0 .
```
Any common numerator/denominator content in ρ divides the physically nonzero displayed denominator; U's coefficient content as a polynomial in u is constant. The source works with the reduced numerator r and the reduced denominator e of ρ throughout, retaining the same projective scale in all four Gauss rows.

To reach the physical seventh independently, use the [homogeneous reverse-fourth moment identities](../sdirk-eight-affine-reverse-gauss-free-star-star-excluded/README.md#independent-homogeneous-mask-at-the-actual-reverse-fourth-physical-seventh). Those four identities depend only on the actual terminal and ninth, not on the geometry of the eighth. At the three backward clocks 1,1+u,1+2u the readings 1,k,−kJ/H are interpolated by (a₀+a₁Y+a₂Y²)/H, where
```
a₀=2u²(u−1),   a₁=−2u(u−2)(2u−1),   a₂=(u−2)(u−1)² .
```
Writing Y=(1−X)/g, their moment combination gives W₁(Y)ω₇=k V₃(Y)b₇:
```
W₁=(3H−a₂(1+k))(Y−1)−k(3a₁/2+2a₂),
V₃=3a₀(Y−1)+a₁(3Y²/2−3Y)+a₂(Y³−3Y²).
```
The symbolic check reconstructs the three donor readings and this linear combination. At X=c₇ multiply by L and use b₇L=ω₇ρQ and ω₇≠0; this requires W₁L−kV₃Qρ=0 without dividing by b₇,W₁,V₃. After multiplying by g³e the original polynomial is exactly divisible by (X−x)(X−c). Call the cubic quotient M. At d on the actual U=0 it vanishes by the eighth ratio (the same moment identities hold there with only its two strict successors). The polynomial divided difference [M(X)−M(d)]/(X−d) vanishes at the distinct physical seventh; its three coefficients have common content exactly a nonzero rational multiple of k. The resulting quadratic mask is denoted M₂.

## Original projections before and after the two exceptional diagonals

Let G₇ be the product at the seven known physical sites (two literal front pegs, gs, gy, x,c,d), scaled by 2 or F as appropriate. If H₂ is the monic product at c₆,c₇, the [corrected nodal identity](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md) requires (G₇ W(L)) H₂ proportional to rQ² modulo L. Multiplication by G₇ W(L) in the four-dimensional quotient is invertible: every known site avoids L and W(L) is a unit. The right side is nonzero in the quotient because r is a nonzero affine (ρ(x)=h(x)≠0) and Q is a unit. Thus the four Cramer numerators never vanish simultaneously physically; their original common content, of (g,u)-grade (16,4), may safely be canceled. The true C₃ coefficient vanishes, and the padded quadratic resultant of C₀+C₁X+C₂X² with M₂ vanishes at the actual c₇. Projecting each separately against D₄ in s gives A,B. This uses padded polynomial identities; no specialized leading coefficient of D₄, the Cramer pair or M₂ is divided out.

| fifth law | (g,u) grades U, A, B | deg Resᵤ(U,A), Resᵤ(U,B) | generic remainder degree |
|---|---|---|---:|
| 2y=3s−1 | (14,5), (74,10), (208,48) | 510,1712 | 244 |
| F(y+s)=E | (14,5), (98,10), (256,48) | 630,1952 | 172 |

The first diagonal α=Resᵤ(U,A) is computed in Q[g] exactly. The second β=Resᵤ(U,B) has the indicated Sylvester upper bound 5 deg_g B+14 deg_u B; equality is proved by reduction at either 30119 or 30137. Original rational denominators are units there and the u-grades are retained. A true finite common gap forces both α,β to vanish even if either polynomial drops u-degree at that particular g.

Factor α over Q. The only immediately deleted factors divide powers of g, F on the second law only, Q(x), or Res_X(L,Q); all four are nonzero physically. The total degrees paid this way are respectively (22,0,20,140) and (22,120,20,200). Next split off the *candidate*, not forbidden, exceptional g factors using the original resultants Resᵤ(U,J) and Resᵤ(U,L(d)). In both fifth laws their squarefree supports are irreducibles μ₁₂ and μ₃₆ of degrees 12 and 36. Their multiplicities in α are (1,2) and (2,2), respectively. On the remaining original monic factor α₀ (degree 244 or 172), the reductions of α₀ and β retain their full original degrees and are coprime, with explicit Bézout receipts for α₀ and β mod α₀. Their original scalar Sylvester determinant is therefore nonzero. No lifting of the generic finite common-root locus is assumed.

**Primary exceptional-field test.** In each of the four original fields Q[g]/(μ), [fields.py](fields.py) computes gcdᵤ(U,A) in that field by the exact Euclidean algorithm (coefficient inverses have rational-polynomial Bézout witnesses against μ). It is **monic linear in every case**. Its exact remainder into J for μ₁₂, or into L(d) for μ₃₆, is zero: in symbols gcd(U,A) divides J or L(d), respectively. Thus *every* genuine common u on the component violates a necessary guard, not merely some u above the same diagonal. The mask B and prime specialization are unnecessary for this exceptional-field argument.

As a separate control, [transfer.py](transfer.py) also obtains the same result at **each** of two places. At every simple component of μ mod p, U and the relevant bad polynomial Z have unit leading coefficients in degrees 5 and 3 or 4, and gcd(U,Z)=gcd(U,A,B) is the same linear polynomial; its root is simple in U. The original divisibility μ | Resᵤ(U,Z) and the unit-leading test guarantee a finite original bad common root. In a single valued algebraic closure of the original g-field above one fixed place, both that bad root and any putative physical gap are integral via U. Both reduce to the same simple root of U. If distinct, their divided difference for U would vanish but reduce to its nonzero derivative. This same-place argument is an independent check, not a prerequisite of the original gcd proof.

## Reproduce

With python-flint 0.9.0 and SymPy run `python -Bu fields.py`, `python -Bu certify.py`, `python -Bu direct.py`, and `python -Bu stock.py LEAN EMPTY_DIRECTORY`. The direct arithmetic at 15233 and 15289 forms the donor interpolant by literal Lagrange rows and solves independently at the four individual Gauss roots instead of the quotient-ring multiplication matrix. It reproduces both complete diagonal grades and common degrees 266,458 with the specified boundary degrees. These are control data, not an argument from the mere absence of points modulo a prime. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuarticGaussFreeStarArithmetic.lean) checks four full reduced generic-diagonal Bézout certificates; neither the original-field exceptional gcd nor the tableau extraction is claimed as an end-to-end Lean theorem.
