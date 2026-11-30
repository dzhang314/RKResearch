# Nine active rows: a constant reverse numerator cannot give the quartic amplitude profile

Consider a strict ten-stage SDIRK8 over a characteristic-zero field with just one quadratic defect, at the zero-weight first stage. Suppose the other nine physical stages have individually nonzero weights and pairwise distinct clocks. For their [nine-site interpolation](../sdirk-eight-silent-one-nine-site-pade/README.md) write D for the monic node polynomial and T(cᵢ)=D′(cᵢ)wᵢ, S(cᵢ)=T(cᵢ)hᵢ for the actual reverse row w and cubic defect h. This packet rules out **T constant and deg S≤4**. T is nonzero by the terminal identity. The paid moments through order seven give I(XʲS)=0 for 0≤j≤3, hence S is a nonzero scalar multiple of the shifted fourth Legendre polynomial L. Nonzero follows from the actual literal defects. The result does not exclude a mixed or pure quintic, nonconstant T, repeated clocks, or all nine-active tableaux. It does not change **10–11**.

## Which existing physical facts carry to nine active rows

The [rank-three active restriction](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#physical-support-without-a-distinct-active-clock-assumption) at nine active stages follows from the saturated flags and the single silent coordinate. Consequently the four *actual* restricted columns h, Ch, Ac³−c⁴/4, Ah have rank at most three. We use only their four-row determinant, **not** the rank-two affine multipliers available in an eight-active reverse-silent case.

Let g=γ≠0. Normalize clocks by g and h by g³. Write A,B for the literal clocks at physical 2,3 and a,b for their known nonzero normalized defects, m for the third-to-second tap in this normalization. With 2v²=1 the chronological star has A=2+2v, B=2−2v, m=0; arithmetic has A=2+2v, B=3+4v, m=(1+6v)/2. Thus a=(A−1)/2, b=(B−1−m)/2. The literal relation bL(gA)=aL(gB) gives a genuine irreducible quartic over Q(v) in either phase. Put Q=L(gA)/a=L(gB)/b≠0. The normalized amplitude law is exactly h(Y)=L(gY)/Q on all nine actual ordinary rows, not a scale inferred by equating individual output weights.

At physical four let s=c₄/g. Its actual three-tap solution yields H(s), the literal cubic determined by
```
H(s) = −[s³/3−s²−(A+B)(s²/2−s)+AB(s−1)] / [−4/3+2(A+B)−2AB].
```
The exact quartic L(gs)−QH(s) is divisible by (s−A)(s−B) in the original diagonal number field. These two roots are genuinely forbidden by nine-site distinctness. Its residual quadratic has nonzero lead 70g⁴ and is divided by this lead to make a monic polynomial, before any specialization. At the physical rear write x=1−g, c=x−gu, k=1+2u−u², d=x−g(2−u) for a star or d=x−2gu for arithmetic. The [literal reverse equations and exact degree-four diagonal/gap routine](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#constant-t-both-literal-fronts-active-full-exclusion) apply verbatim to this part only: they need the actual ratios w₁₀/b₁₀ and w₉/b₉, both literal fronts and the last three physical rows ordinary and distinct, h proportional to L there, k≠0, and no eighth-versus-ninth weight equality. Here the nine-site reverse row gives k≠0. The front/gap data in `exact_gap` do not use the older packet's ordinary-silent fourth or its eight-active nodal equations. Only physical coincidences and forbidden u=0,k=0 factors are removed in the original field. The resulting monic gap degrees are **0,5,2,4** for star/star, star/arithmetic, arithmetic/star and arithmetic/arithmetic. Thus the candidate bases are finite independently of any fifth determinant.

## Reconstruct three missing sites, without replacing the ninth-site correction

The corrected [nine-site identity](../sdirk-eight-silent-one-nine-site-pade/README.md#exact-scalar-equation-and-support-consequences) is S(W_D+δ)−DW_S=P₁T², with δ the unpaid eighth moment. At a root ξ of ℓ=L/70 the correction drops out **there**, not everywhere. With W=I((ℓ(X)−ℓ(Y))/(X−Y)) the actual affine P₁ has shape
```
ρ(X)=(X−c)k L(x)+(x−X)L(c);
D(ξ)W(ξ) is proportional to ρ(ξ).
```
P₁ is nonzero; the two values at distinct x,c determine its line (and cannot both vanish). Write G for the monic product of the six *physical* known sites gA,gB,gs,x,c,d, and D=G(X)(X³+d₂X²+d₁X+d₀). At the four simple Gauss roots we have four linear equations for d₀,d₁,d₂ and a common scale:
```
G(ξ)d₀ + ξG(ξ)d₁ + ξ²G(ξ)d₂ + κρ(ξ)/W(ξ) = −ξ³G(ξ).
```
They do not divide by G(ξ), L(x), L(c) or L(d). Their four-by-four determinant is a unit on all surviving finite sections. The actual fifth c₅/g must therefore annihilate the reconstructed cubic U(Y)=(gY)³+d₂(gY)²+d₁gY+d₀.

## A true degree-five gate at physical five

For a row at Y with normalized amplitude H, the strict nonfirst predecessor tap moments, after accounting for the actual stage-one feed, are
```
M₀=Y−1−2H,    M₁=Y²/2−Y−2H,    M₂=Y³/3−Y²−4H/3.
```
The first two moments determine physical fourth taps at A,B. The first three determine physical fifth taps λⱼ at A,B,s by a distinct-node Vandermonde. The actual two pure reads are τ=Y³−Y⁴/4+2H+∑λⱼtⱼ³ and α=H+∑λⱼhⱼ, with the two and three predecessors respectively. At A,B these quantities are the actual literal reads, including m in the third row. The four rows of [H,YH,τ,α] at A,B,s,Y have determinant E(Y); at five use the actual H=h(Y). Rank at most three requires E(c₅/g)=0, independent of the nodal cubic. E has degree ≤5 directly from these polynomial inputs and has exact degree five in every section. No condition at a later physical stage is needed.

| literal head / rear | original monic gap degree | fourth–gap triples per embedding, including diagonal | gcd(U,E) at every triple |
|:---|---:|---:|:---|
| star / star | 0 | 0 | empty over the original field |
| star / arithmetic | 5 | 40 | 1 |
| arithmetic / star | 2 | 16 | 1 |
| arithmetic / arithmetic | 4 | 32 | 1 |

At 30119 and 30137, both split v-embeddings retain the monic original degree-four diagonal, its true monic quadratic fourth and each true monic rear. All coefficient denominators in the original fixed algebra are units at the selected place; their maps into the actual residue fields check this, and all eliminated leading coefficients are retained. Thus any characteristic-zero triple would specialize. All irreducible fourth and rear factors over each diagonal component are taken in a common finite splitting field, with every pair of roots included; Frobenius covers the other embeddings of that diagonal component. At every residue the Cramer determinant and g are units, so U has integral coefficients with unit leading coefficient and the actual fifth would specialize as well. Its two necessary polynomials have resultant nonzero in every section. Neither numerical roots nor partial residue coverage are used. The six pegs prove distinct at these sections; no shared Gauss-root case was omitted.

Run `python -Bu certify.py` with python-flint 0.9.0 and SymPy. The [public stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8NineActiveConstantReverseQuartic.lean) checks the twelve prime/diagonal Bézout receipts of the per-section norm products; `python -Bu stock.py LEAN EMPTY_DIRECTORY` checks their public imports. Independently `python -Bu direct.py` at 20353 and 28921 recomputes the literal diagonal and rear equations from scratch, finds D by a six-by-six coefficient solve at the six actual pegs modulo ℓ (no Gaussian evaluation or invertible Cramer used from the first solver), and tests the actual three-tap fifth using the single residual determinant after interpolation at A,B. The physical bridge and finite-algebra lifting are written proofs, not an end-to-end Lean tableau theorem.
