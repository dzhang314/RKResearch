# Nine ordinary nonzero rows cannot have constant T and a pure fifth Legendre amplitude

At strict ten-stage SDIRK8 in characteristic zero, take a sole nonzero quadratic defect at the ordinarily silent first, with **nine individually nonzero remaining weights at nine distinct clocks**. In the [corrected nine-site identity](../sdirk-eight-silent-one-nine-site-pade/README.md), assume T nonzero constant and S proportional to L₅=−1+30X−210X²+560X³−630X⁴+252X⁵. This entire subcase is impossible. A genuinely mixed quintic, nonconstant denominator, repeated sites, and the real 10–11 interval remain separate. This argument concerns nine active rows, not nine physical sites with one additional silent weight.

## Finite true head–fourth–rear triples

In units of the strict nonzero diagonal g and normalized cubic defect, let A,B be literal clocks and a,b their actual nonzero amplitudes; these and the two rear phases are the [actual chronology and ratio laws](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#constant-t-both-literal-fronts-active-full-exclusion). No rank-two pure-four relation from that eight-active packet is used. The constant numerator gives h(Y)=L₅(gY)/Q on all nine ordinary rows, with Q=L₅(gA)/a=L₅(gB)/b≠0. The two literal constraints give the exact polynomial aL₅(gB)−bL₅(gA) of degree five over Q(v), 2v²=1, with both conjugate choices of v retained. The factorization and every subsequent guard division are first taken over that number field. At stage four the actual [three-tap cubic H(s)](../sdirk-eight-silent-two-equal/README.md) must satisfy L₅(gs)−QH(s)=0. The padded roots A,B divide over each original diagonal component and are forbidden by distinctness. The remainder is monic of degree three after division by its nonzero leading coefficient 252g⁵.

Put x=1−g, c=x−gu, d=x−g(2−u) for a star or x−2gu for arithmetic, k=1+2u−u². The affine reverse row yields these necessary equations even if an individual Legendre value on the rear is zero:
```
star:       (2−u)L₅(c) − u L₅(d) + 2(u−1)kL₅(x) = 0,
arithmetic: H₃(u)L₅(d) + 2J(u)L₅(c) − kJ(u)L₅(x) = 0,
H₃=−2+u+4u²−u³,   J=2+3u−12u²+4u³.
```
Over the true diagonal quotient remove only k=0, u=0 or pairwise collisions among gA,gB,x,c,d (all forbidden here). No factor is removed merely because it vanishes in a sample field. The residual monic gap degrees by head/rear are 0,6,2,5: star/star is already impossible. The degree-three fourth is independent of this rear gap at fixed diagonal; all pairs of roots are used.

## Five nodal coefficient conditions rule out all the triples

Use monic ℓ=L₅/252 and W=I((ℓ(X)−ℓ(Y))/(X−Y)), invertible in the degree-five algebra modulo ℓ. The actual affine line P₁ has shape ρ(X)=(X−c)kL₅(x)+(x−X)L₅(c); the two calibrations use w₁₀/b₁₀=−g² and w₉/b₉=−g²k, not equality of ordinary weights. For D monic of degree nine the nine-site identity is
```
S(W_D+δ)−D W_S=P₁ T² .
```
Reducing **modulo ℓ** drops the unpaid δS term legitimately and gives D proportional to ρ/W there. Let G be the product of the six monic factors at the physical known sites gA,gB,gs,x,c,d. The missing three ordinary clocks give a monic cubic C with D=GC. Thus the five vectors
```
G, XG, X²G, X³G, ρ/W   in K[X]/(ℓ)
```
are linearly dependent. The actual leading coefficient of C is one, so this dependence cannot have every coefficient zero. In fact the five-by-five coefficient determinant is a unit in every one of the following finite sections:

| head/rear | genuine gap degree | geometric (g,s,u) triples per v-embedding |
|:---|---:|---:|
| star/star | 0 | 0 |
| star/arithmetic | 6 | 90 |
| arithmetic/star | 2 | 30 |
| arithmetic/arithmetic | 5 | 75 |

The proof places are 30119,30137, both embeddings. The original monic diagonal, fourth and rear quotients and their coefficient denominators preserve their degrees there, so every characteristic-zero candidate can be specialized. For each irreducible diagonal, the code factors the fourth and gap over its residue field and takes all roots of both in one extension of relative degree the lcm of the two irreducible degrees. Frobenius then covers every conjugate diagonal. The determinant remains nonzero for each of the **195** triples; this excludes the original solutions rather than merely documenting a modular search. No fifth-stage equation or sign assumption is needed.

Run `python -Bu certify.py` (python-flint 0.9.0 and SymPy). The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8NineActiveConstantReversePureQuintic.lean) checks the twelve independent diagonal/aggregate Bézout receipts; use `python -Bu stock.py LEAN EMPTY_DIRECTORY` for its public importer. The control `python -Bu direct.py` at 20353,28921 and both embeddings recomputes the two origin equations and seeks D=ℓ times a monic quartic plus a multiple of −ρ/W mod ℓ. Five of the six physical nodal equations uniquely determine the five unknown coefficients, but the sixth fails in every section. It does not use the primary coefficient determinant. The irreducible-field and tableau implications are written proofs, not formalized in the stock module.
