# A singleton at the first interior height of a depth-seven order-eight strict SDIRK leaves one irreducible diagonal factor

Work over a characteristic-zero field, ordinary order at least eight, common nonzero diagonal g, lower triangular A and at most ten physical stages. Give all ancestors of nonzero individual output weights their true forward heights. At exact active depth seven, [the two-doubleton theorem](../sdirk-eight-depth-seven-two-distinct-interior-doubletons/README.md) already forces ten active stages, one stage at each endpoint and two interior doubletons each having two different physical clocks. Suppose **height 1 is a singleton**. Then **heights 2 and 3 are singletons**, the fourth singleton interior height is 4, 5 or 6, and the diagonal must satisfy the single irreducible degree-42 polynomial `d42` in the [earlier explicit candidate file](../sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json). Its 16 real roots are all positive, already isolated there. For each embedding of this diagonal field, there is at most one possible first interior clock; the three cubic equations below have the same unique first-clock candidate in all three remaining layouts. These are necessary equations only. Other layouts with height 1 doubled and other active depths are not ruled out here. The unrestricted real width interval remains 10–11. **No individual output weight is assumed nonzero except as built into the definition of active path.**

## Why the two physical cubic identities apply without full output support

Put N=A−gI, c=A1, C=diag(c), h=c−g1=N1 and d=Ac−c²/2, with coordinate powers understood. Let E_j be the physical stage columns spanned by rooted forward features of degree at most j, F_j the part realizable at that grade with zero polynomial profile. For every characteristic-zero field and nonsingular lower-triangular A, R=CA−AC−A² is lower triangular with diagonal −g², injectively sending E_j to F_{j+2}: its continuous profile is xJ−Jx−J²=0. At grades 3,5,7, respectively, the first 4,3,1 scalar powers 1,c,… are independent modulo F_j. Indeed test on 1,c,… to obtain the rational Hilbert matrices of sizes 4,3,1, respectively, with the sum of degrees at most 7; each has nonzero Cauchy determinant. Thus e₃≥4+dim F₃, e₅≥3+e₃ and 10≥e₇≥1+e₅. Hence the *literal physical space* F₃ has dimension at most two. This is also the saturated forward flag in the [nonsingular duality note](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md), without its forward-to-reverse full-weight isomorphism.

Both d and Nd=Ad−g d belong to F₃ (the former has grade two and zero profile, and integration takes zero to zero). The unique height-0 stage has d₀=g²/2 and (Nd)₀=0. If t=c₁−g for the unique height-1 stage (subscripts from now on denote heights), its only strict predecessor is the sole height-0 stage, with coefficient t≠0. At height 1, d₁=g²/2+gt−t²/2 and (Nd)₁=tg²/2≠0. These two true coordinate evaluations therefore distinguish a basis d,Nd of F₃, irrespective of b. The two-pivot calculations of the [physical rank note](../lower-triangular-rk-full-support-defect-rank/README.md) give
```
h ⊙ d = β N d,        β = 1+2t/g−t²/g²,
2 N(h²) = N²h + h ⊙ (Nh).
```
Indeed the first relation is equality of two degree-through-three zero profiles agreeing at these two coordinates. For the second, use the zero-profile degree-through-three vector 3(Ac²−c³/3)−2(A+C)d; the two coordinates vanish, then expand and shift by g. The rank note’s full-support dimension theorem is not used here.

Each height-2 row i has a nonzero edge from the unique height-1 stage, and no other lower predecessor has nonzero h. Also (N²h)_i=0. The second identity gives h_i=2t. A doubleton at height 2 would therefore have equal clocks, impossible. Now write s=N₂₁≠0 for the true feed from height 1 to the sole height-2 stage. Its other possible strict coefficient equals 2t−s from height 0. In particular
```
d₂=g²/2+2gt−2t²+st,       (Nd)₂=t g²+s(gt−t²/2).
```
Inserting these in the first identity and canceling only the proved t≠0 gives
```
s (2t−β(g−t/2)) = t(3t−2g).
```

## A grade-seven physical measurement of the same feed

Let L=8! bᵀN⁷1≠0 by the [tall-root exclusion](../sdirk-eight-tall-root-active-depth-at-least-eight/README.md); for x=c₁=g+t put W(x)=8! bᵀN⁵(C−xI)N1. The two columns N²1 and (C−xI)N1 vanish below height 2 and have entries st and 2t² at its unique stage. The row bᵀN⁵ is zero above height 2. It follows directly that s W=2t L. Eliminate s by multiplication, not by inverting its coefficient, β, W, or a Möbius slope. With B=g²+2gt−t² this gives the true cubic in x
```
J(x) = (3t−2g)g² W(x) − [4t g² − B(2g−t)] L = 0,       t=x−g.
```
The sole cancellations needed in the derivation are 2 and g (field/strictness) and the physical height-1 edge t. Vanishing of either coefficient involving the next feed is covered.

## Exact coverage and independent replay

The original four-singleton packet supplies two raw homogeneous cubics f,h in the genuine first physical clock x; their coefficients lie in ℤ[g]. True solutions satisfy both, even at singular reconstructed maps or zero leading coefficients, by that packet’s division-free transport. For each of the six layouts containing singleton heights 1 and 2 take the full 6×6 degree-three homogeneous resultants for (f,h), (f,J), (h,J). A true finite x gives a nonzero monomial vector in the nullspace of each corresponding Sylvester array; drops in specialized degree are not discarded. Their *original* degrees in g are respectively 204,111,140. The primitive parts of their common gcds are exactly as follows, up to sign:

| Four singleton heights | Original common factor |
|---|---|
| 1234, 1235, 1236 | g¹⁸ L³ d42, up to nonzero rational scaling of L |
| 1245, 1246, 1256 | g¹⁸ L³, up to that scaling |

The previously paid g≠0 and L≠0 give the statement. Inside the original irreducible field ℚ[g]/(d42), Euclid’s algorithm for the three specialized finite-clock cubics yields a monic degree-one gcd, identical in the three cases. Thus the first clock is uniquely fixed in that field if a physical tableau exists, even over extensions. The exact scripts can reconstruct it; the receipts hash its ascending rational coefficients. No modular specialization or numerical root test participates.

* `python3 -Bu certify.py` with python-flint 0.9.0 reconstructs all three original determinants, their complete gcds and the original degree-42 field calculation (a few seconds).
* `python3 -Bu direct.py` starts instead from the literal rooted-tree factorial reader. It evaluates the *actual three-row matrix* at two feeds s=0,1 and eliminates its original residual against the independent measurement of s. Exact four-point interpolation at t=1,2,3,4 reconstructs the three cubics from physical evaluations. Independently working in **every** prior original candidate field for the six layouts, it recomputes all 16 triple gcds without a g-resultant. The only nonconstant gcd is the same unique first clock in the three surviving d42 cases (about 10–30 seconds).
* `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the [stock Init.Grind module](../../lean/RKCert/ReviewedNative/SDIRK8DepthSevenSingleFirstLevel.lean) and imports both public scalar identities in a separate consumer. These verify the physical feed expansion and elimination, not the whole chart theorem from HasOrder.
