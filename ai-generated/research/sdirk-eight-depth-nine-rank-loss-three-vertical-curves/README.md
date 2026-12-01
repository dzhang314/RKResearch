# Three projected vertical curves contain no physical unequal-ratio clock-carrier rank loss

Consider an ordinary order-at-least-eight tableau over a characteristic-zero field with a common nonzero diagonal γ, at most ten stages and an actual nine-edge path. Write u,v for the true initial normalized shifts at its ordinary and signed-reverse ends, σ=u+v, π=uv. Let J be the three-by-four matrix of the [original fourth-clock bilinears](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md). **If rank J≤2, then none of the three explicit cubics (C_c(γ,σ)), c=0,1,2, can vanish.** This excludes every actual point over these three plane curves, not just the particular nonphysical points with u=c or v=c. It does not exclude rank loss elsewhere, or assert that the real strict stage interval 10–11 has changed.

## Which three curves?

Both true shifts avoid 0,1,2 by the [no-vertical theorem](../sdirk-eight-depth-nine-no-vertical-ends/README.md) and the nonzero initial edge. Use the [clean-source exclusion](../sdirk-eight-depth-nine-clean-source-impossible/README.md), the [both-first-clean cut](../sdirk-eight-depth-nine-both-first-defects-clean-impossible/README.md) and the equal-ratio [lost](../sdirk-eight-depth-nine-equal-lost-impossible/README.md), [positive](../sdirk-eight-depth-nine-equal-positive-scale-impossible/README.md) and [remaining scale](../sdirk-eight-depth-nine-equal-other-scales-impossible/README.md) exclusions. Thus all ten true original quadratic defects are nonzero, and u≠v. The independent [Legendre quartic Segre polynomial G](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) vanishes irrespective of its own calibration rank. No fourth clock, original weight, or cofactor is being solved for.

Let q₀,…,q₃ denote the signed maximal minors of J **after** their original common division by the physical unit γ⁴u³(u−1)²(u−2)v³(v−1)²(v−2). The [middle carrier](../sdirk-eight-depth-nine-middle-rank-exact/README.md) gives W=8! R N³H≠0, the product through the three consecutive central edges with both live accelerators. In the original polynomial ring W exactly divides q₀. Form the four primitive symmetric polynomials
```
H₀=prim(q₀/W),  H₁=prim(q₁+q₂),  H₂=prim((q₁−q₂)/(u−v)),  H₃=prim(q₃),
```
where prim discards only rational numerical content after conversion to (γ,σ,π). Exact division and exchange symmetry are verified in the original integer ring. On rank≤2 all four vanish. Their degrees (γ,σ,π) are respectively (16,9,9), (24,12,12), (23,11,11), (25,12,12). For symmetric G they are (16,15,14). Define π_c=c(σ−c). The primitive irreducible (3,3) factor of gcdⱼ Hⱼ(γ,σ,π_c) is (C_c), with positive lex-leading coefficient. For explicit coefficients, each row below lists its four σ-polynomials in descending γ-powers:
```
c=0: 672σ³−336σ²; −252σ³+504σ²−252σ; 36σ³−126σ²+126σ−36; −2σ³+10σ²−15σ+6.
c=1: 420σ³−1470σ²+1680σ−630; −180σ³+900σ²−1440σ+720; 30σ³−195σ²+405σ−270; −2σ³+16σ²−41σ+33.
c=2: 240σ³−1560σ²+3360σ−2400; −120σ³+960σ²−2520σ+2160; 24σ³−228σ²+708σ−720; −2σ³+22σ²−79σ+92.
```

As context, the **three complete original** π-resultants Res(H₀,Hᵢ) for i=1,2,3 have bidegrees (350,108), (334,99), (359,108). Their primitive common gcd has exact factorization γ⁴⁴ C₀³ C₁² C₂ M with one irreducible M of bidegree (173,42), up to sign. A common plane zero need **not** lie on this gcd. Outside the three excluded curves, the large component M and any isolated common zeros of the residual plane equations must still be kept. Even a point of their intersections *on* C_c is covered by the argument below. No binding or conclusion is obtained by deleting a plane gcd from every equation.

## The actual nonvertical point earns four divided differences

For a fixed c, let Ĥⱼ=[Hⱼ(γ,σ,π)−Hⱼ(γ,σ,π_c)]/(π−π_c). These are integral polynomials by the monic difference identity; they have π-degrees 8,11,10,11. If C_c vanishes then each subtracted constant vanishes. The actual denominator is (u−c)(v−c)≠0, so the same point satisfies Ĥ₀=Ĥ₁=Ĥ₂=Ĥ₃=G=0 even if π differs from the artificial branch. This step is made over the original field, not inferred from a modular zero and not obtained by division by C_c.

For Yᵢ=Ĥ₁,Ĥ₂,Ĥ₃,G put Rᵢ=Res_π(Ĥ₀,Yᵢ) and Aᵢ=Res_σ(C_c,Rᵢ). An actual finite (γ,σ,π) makes each padded determinant zero, including specializations where one or both leading terms disappear. The exact original degree and zero order of **the full first** univariate determinant after harmless numerical normalization are:

| c | inner (γ,σ) | outer nominal γ bound | actual γ degree | actual order at γ=0 | strict degree |
|---|---|---:|---:|---:|---:|
| 0 | (325,88) | 1239 | 1154 | 125 | 1029 |
| 1 | (348,88) | 1308 | 1164 | 128 | 1036 |
| 2 | (368,88) | 1368 | 1210 | 118 | 1092 |

For inputs of π-degrees m,n and total (σ,π)-degrees d,e, the Sylvester expansion selects n coefficients of the first and m of the second with total π-weight mn. Thus its σ-degree is at most nd+me−mn. The corresponding γ limit is n·degγ(first)+m·degγ(second). Consecutive signed integer grids through both complete bounds recover all inner coefficients. The outer bound is 3·degγ(R₁)+3·degσ(R₁); the complete consecutive γ grid determines its original integer polynomial, not just its leading degree at some residue. Padded resultants are used at all sampled drops. For the other three determinants the actual σ-degree of the inner reduction, respectively 80,88,120, attains its original total-degree bound; the first likewise has σ-degree 88. All input π-degrees and C's σ-degree survive at the two proof places. Consequently the modular companion resultants are the true original padded resultants modulo p, up to fixed nonzero rational numerical normalization.

The original strict first polynomial A₁/γ^ord has both leading and constant coefficient nonzero modulo each of 1009 and 2011, for each c. All remaining coefficients are integral. Any true nonzero algebraic γ and its reciprocal would therefore be integral over either local base, and its place extends by lying over; algebraicity itself follows from that nonzero original first polynomial. No integrality of σ,π or individual tableau taps is needed: they were eliminated before specialization. But the reduced strict first polynomial and the three complete raw companions have gcd one, independently at each prime. Equivalently this is a degree-preserving univariate coprimality transfer. A diagnostic prime 2003 was not used: the c=2 strict gcd there retains a linear factor. No candidate is excluded by that residue alone.

## Reproduce

With python-flint 0.9.0 run `python3 -Bu certify.py`, then `python3 -Bu kernel.py`; together these produce `full-exact.txt`. Run `python3 -Bu direct.py` separately. The latter starts from literal rooted-tree words and a different three-node Legendre interpolation at 43 integer diagonal sections, keeps the two ratios symbolic, transforms to symmetric variables by lex-leading subtraction, and constructs all divided differences by telescoping powers. It checks all 24 complete outer polynomials by padded full univariate grids; when their degrees exceed 1008, it supplements the base field by distinct elements in its quadratic extension. The cubic-resultant values there use a separate Euclidean formula. The six full Bézout identities, with their integer no-carry checks, are verified by the [portable source](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineRankLossVerticalCurves.lean) and `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` including a public import consumer. The tableau implication is a source theorem, not an end-to-end native HasOrder theorem.
