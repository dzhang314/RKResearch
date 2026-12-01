# A shared root of the true affine T and quintic S cannot be Gaussian

In the characteristic-zero, ten-stage strict SDIRK order-eight [nine-site chart](../sdirk-eight-silent-one-nine-site-pade/README.md), assume the first defect alone is nonzero and the nine nonfirst clocks are distinct. Ordinary support is either all nine, or eight with an additional ordinary-silent, reverse-live row. If deg T=1 and deg S=5, a common root β of T,S is an actual ordinarily active site with wβ=hβ=0 and C(β)≠0, where C is the monic quartic quotient. **In fact ℓ₄(β)≠0:** a shared Gauss root is impossible at every physical position. This is not an exclusion of all true shared roots or of width ten. The real interval remains 10–11.

There is a separate consequence for nine active weights: if gcd(S,W(S)) is nonconstant then S=Pℓ₄ with genuinely affine P, P and ρ proportional, T and S coprime, and **the affine pole and all nine physical clocks avoid the Gaussian nodes**. This does not exclude that Gauss-free singular quintic. With an eighth active weight count and additional reverse-live silent coordinate the entire singular quintic was already excluded independently.

## Why this coincidence is singular, including the genuine marked weight

The [weight-independent smooth-profile theorem and marked moment identity](../sdirk-eight-affine-quintic-smooth-profile-excluded/README.md#the-genuine-shared-root-and-its-zeroth-moment) gives C=ℓ₄+mK₃(X,β) with m=bβ C(β)≠0. At ℓ₄(β)=0 its original identity says bβK₃(β,β)=1; one must not divide by 1−bβK₃(β,β). The exact Christoffel–Darboux polynomial identity gives
```
S ∝ (X−β)C = [(X−β)+2800mℓ₃(β)]ℓ₄(X).
```
Since ℓ₃ and ℓ₄ are coprime, the resulting affine factor P and T have different roots. The earlier [support split](../sdirk-eight-affine-quintic-smooth-profile-excluded/README.md#singular-quintic-consequences-separately-by-support) excludes the eight-active/extra-reverse-live layout immediately. With nine active weights it gives the original polynomial identity
```
ℓ₄ R−D W(ℓ₄)=κ(X−β)²,  κ≠0.
```
This cancellation is in the polynomial ring, regardless of whether the root of P coincides with some other physical clock. At every Gauss ξ the identity gives D(ξ)=0 iff ξ=β. On a nonmarked stage the **individual** normalized reverse/ordinary ratio is proportional to Cβ(cᵢ), with Cβ=ℓ₄/(X−β); this follows by evaluating the identity and using D′w∝cᵢ−β (or by cancelling the polynomial X−β first). The true forward amplitude off β is (an unknown affine polynomial) times Cβ. At β itself the true h=w=0, not the value of this quartic extrapolation.

The literal second and third have nonzero h; terminal and ninth have nonzero w. Thus β can only be at 4,5,6,7,8. The first physical clock need not be distinct from all nonfirst clocks; it is not an additional marked coordinate in this argument.

## Eighth is separate

At a genuinely marked physical eighth b₈≠0 and w₈=0. A star rear has a nonzero eighth ratio, so the rear is arithmetic with J(u)=4u³−12u²+3u+2=0. Write g=γ, x=1−g, c=x−gu, d=x−2gu. Here d=β, g=(1−β)/(1+2u), and gcd(1+2u,J)=1. At the **unmarked** ninth and tenth their actual ratio law gives Cβ(c)=k Cβ(x), k=1+2u−u². Since c−β=(x−β)/2 and x−β≠0 this requires 2ℓ₄(c)=kℓ₄(x). For L=70ℓ₄ and E=1+2u form
```
F=2 E⁴ L((β+(1+β)u)/E) − k E⁴ L((β+2u)/E).
```
The exact rational reduction of F modulo L(β),J(u), followed by two scalar resultants, is nonzero. Its final rational norm is 2⁹3⁷5³·2659·7523·2993641579/7³ in the normalization of [marked_eighth.py](marked_eighth.py). A true eighth would give a common root and make that norm zero; no Gaussian weight ratio is taken at β.

## Fourth through seventh: genuine rear diagonal degrees three and fourteen

For the remaining placements x,c,d are unmarked. At all three use the actual forward-looking ratio laws independently of any equality among original output weights. Put Cβ(X)=X³+q₂X²+q₁X+q₀. For a star rear c+d=σ=2(x−g) and Cβ(c)=Cβ(d)=kCβ(x). Since c≠d the first equality gives π=cd=σ²+q₂σ+q₁. Thus Cβ(c)=Cβ(d)=q₀−π(σ+q₂). Also k=1+B(x)/g², B(X)=X²−σX+π. The original scalar equation is exactly
```
g²[q₀−π(σ+q₂)]−[g²+B(x)]Cβ(x) = −B(x)[g²(x+σ+q₂)+Cβ(x)].
```
Here B(x)=(x−c)(x−d)≠0, so the remaining diagonal equation is cubic. This determines the unordered rear pair polynomial B; the later ordinary tests depend only on this pair, not on which is ninth.

For arithmetic set d=x−2gu, H=−2+u+4u²−u³. At the three unmarked sites the actual ratios 1,k,−kJ/H give necessary conditions
```
A=[Cβ(c)−k Cβ(x)]/u,
B=[H Cβ(d)+2J Cβ(c)−kJ Cβ(x)]/u² .
```
Over Q[β]/(ℓ₄) their (g,u)-grades are (3,2),(3,3) and the u-leading coefficient of A is −g³. The source computes their true padded u-resultant and divides by exactly one g in the original ring, leaving degree fourteen in g. The sole removed diagonal is impossible. Both rear calculations in [rear.py](rear.py) are original polynomial arithmetic, not deductions from splitting patterns observed modulo a prime.

## Test the actual chronology

With g,β fixed the nonzero normalized forward readings a,b at literal A,B uniquely calibrate the profile F(Y)=Cβ(gY)(l₀+l₁Y), since Cβ(gA),Cβ(gB),B−A are nonzero. This is the correct forward reading at every nonmark and is **never** imposed at β.

* **Fourth mark:** the actual cubic from the physical three-tap solve must satisfy H₄(β/g)=0. This fails before assuming any smooth fourth formula.
* **Fifth mark:** four is unmarked, so s=c₄/g satisfies D₄=[F(s)−H₄(s)]/[(s−A)(s−B)]. For each such s, evaluate the rank-three determinant from physical h,Ch,Ac³−c⁴/4,Ah at y=β/g with **actual H=0**. Its value is nonzero.
* **Sixth or seventh mark:** four and five are both smooth. The same literal determinant E₅(y) with fifth H=F(y) has the three earlier marked polynomial factors y−A,y−B,y−s by padded previous rows. These three factors are nonzero at the real physical fifth (and at a physical fifth over any field by distinctness); the quotient P₂ has degree at most two. Independently, write D=(X−β)D₈. The original identity gives CβR−D₈W(ℓ₄)=κ(X−β). At each of the three Gauss roots ξ different from β the six known nonmarked physical sites gA,gB,gs,x,c,d have product G₆ and D₈=G₆H₂ where the unknown monic pair consists of gy and the other nonmarked middle site. With V=G₆(ξ)W(ℓ₄)(ξ), the three rows for the two lower H₂ coefficients and κ are [V,ξV,ξ−β], right side −ξ²V. The three Cramer determinants give d₀+d₁gy+d₂(gy)²=0 (necessary even if determinant d₂ vanishes). This polynomial is coprime to P₂ in every section.

For the fourth/fifth determinant and the already-paid literal moment systems see the [smooth-legendre proof](../sdirk-eight-affine-quintic-smooth-profile-excluded/README.md#free-affine-t-and-the-corrected-nodal-scalar). The test retains the physical mark rather than giving it a rational extrapolation.

## Why the finite sections prove the original assertions

Both proof primes 30119,30137 split the Gaussian quartic and 2v²−1 with simple roots. A true v,β is integral there; every pair is included. The original g equations retain their full leading grades 3,14 and are squarefree, giving integral g at a common place. For the arithmetic rear the actual A,B retain degrees 2,3 and have a unique common linear u factor at every residual diagonal, with the leading −g³ a unit; all true u lifts are therefore represented. On star the complementary B(x) is a unit in every retained section. The front normalizations and all denominators are units. For non-fourth marks D₄ retains its quadratic leading term and simple roots. Both s roots are included explicitly in their common finite extension. All tested fourth/fifth scalar values are nonzero; the two fifth polynomials in the middle-mark branch have full degrees 2,2 and nonzero resultant. No real-root enumeration or inference from absence of prime-field points is used. Per v, β and forward head the two rear geometries contribute 3 and 14 g sections, then 6 and 28 (g,s) sections. Both ordered front embeddings are counted.

With python-flint 0.9.0 and SymPy run `python -Bu marked_eighth.py`, `python -Bu certify.py`, `python -Bu direct.py`, `python -Bu stock.py LEAN EMPTY_DIRECTORY`. The independent direct check at 15233,15289 projects onto u **first** and recovers g, distinguishing both choices of the star rear pair (six vs three). It uses the cubic quotient directly for marked eight. For the other marks it solves six coefficient equations for the monic physical degree-eight nodal polynomial in the quotient by G₆, reconstructs H₂, and uses raw scalar tap solves for the fifth rather than the three individual Gaussian Cramer rows. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticSharedGauss.lean) checks 64 finite-product Bézout receipts. The original eliminations, field transfer and tableau geometry are supplied at source level.
