# Unequal ratios at depth nine: an all-dirty strict order-eight diagonal has only finitely many values

Work over a characteristic-zero field. Suppose an ordinary order-≥8 lower triangular tableau has at most ten physical stages, a common nonzero diagonal g, and exact active depth nine. Suppose every original quadratic residual δᵢ=(Ac−c²/2)ᵢ is nonzero. Let u, v be the true initial normalized clock shifts at the ordinary and signed reverse ends. **If u≠v, g belongs to a finite algebraic set.** Neither symmetry nor any restriction on the other clock coincidences is assumed. This does not assert the finite set is empty, that each such g is realizable, or that the real strict stage interval has changed from 10–11. The equal-ratio phase, including its calibration rank loss, is not removed by this packet.

## A second original Segre equation, before either fourth clock is known

The [all-dirty Legendre complete intersection](../clock-localized-tail/tied-stage-floor/SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md) and [all-dirty physical clock census](../sdirk-eight-all-dirty-clock-census/README.md) give distinct actual (clock,δ) pairs, all individual bᵢ nonzero, and an original quartic relation. The characteristic-zero Hilbert-form and triangular rank argument is as in the [signed flag](../sdirk-eight-saturated-signed-reverse-heights/README.md); no real order or positivity is used here. In the normalization dᵢ=2δᵢ/g² take
```
L(c)=70c⁴−140c³+90c²−20c+1=dᵢ[A(cᵢ)+B dᵢ],  c=cᵢ,
```
where A has degree ≤2 and B≠0. The shifted Legendre trace L satisfies L(1−c)=L(c). The [true weighted defect comparison](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md) gives diag(b)δ=λδ′ with λ≠0, where δ′ is the unnormalized signed defect (in reflected ordering). Thus at a reverse prefix the actual d is λ times the local normalized d′=2δ′/(g²b) on that **same** stage. This is not equality of raw weights, or a claim that every signed product is an order condition.

At either side put s=u or v and
```
β(s)=1+2s−s²,  k(s)=4s−β(s)(2−s),  j(s)=4s³−12s²+3s+2,
τ(s)=1+4s−4s²+4s²(3s−2)/k(s)=−β(s)j(s)/k(s).
```
The local first three clocks are g,g(1+s),g(1+2s), by the [ordinary](../sdirk-eight-saturated-first-two-heights/README.md) and [signed](../sdirk-eight-saturated-signed-reverse-heights/README.md) singleton laws. Their normalized defects are 1,β,τ: the actual height-2 accelerator equation gives the strict normalized tap from height 1 equal to 2gs(3s−2)/k. Here k≠0 in this chain: if k=0 the height-2 equation would give 3s−2=0 (g,s and the locally normalized input are nonzero), whereas k(2/3)=4/27. All of s, β, j are nonzero from the live first edge and the three individually nonzero true residuals. These facts apply in the opposite direction after the same-site normalization above. Also the [no-vertical result](../sdirk-eight-depth-nine-no-vertical-ends/README.md) excludes s=1,2.

In the *original physical clock variable* interpolate D_f through 1,β(u),τ(u) on the first three points, and P_f through L(c) divided by those values. Similarly D_r,P_r use the normalized reflected data 1,β(v),τ(v) on the actual original coordinates 1−g,1−g(1+v),1−g(1+2v). There are three distinct interpolation sites **within** each prefix. The original quartic then implies two polynomial identities
```
P_f=A+B D_f,      P_r=λ A+λ² B D_r.
```
Consequently the 3-by-4 matrix of coefficients of P_r,−P_f,D_f,−D_r annihilates (1,λ,λB,λ²B). This holds at every physical rank. To record the exact clearing, let e(s)=2(gs)² k(s)β(s)[k(s)τ(s)] and multiply the two local interpolants by their own e. The actual kernel vector of the resulting matrix is (1,λe(v)/e(u),λB e(v)/e(u),λ²B), up to a common scalar. If q₀,…,q₃ are its signed 3-by-3 cofactors in the listed column order, the raw polynomial H=e(v)²q₀q₃−e(u)²q₁q₂ vanishes. At rank ≤2 all four are simply zero; no cofactor of this new matrix was divided by.

In ℤ[g,u,v] the literal coefficient identity is
```
H=1024 g⁶ (u−v) D(u)D(v) G,     D(s)=s⁸ β(s)⁶ k(s)² j(s)².
```
The primitive G has tridegree **(16,15,15)**, 4199 nonzero coefficients, and is symmetric under swapping u,v. The original identity, not reduction-place factorization, earns every removed power. The counts and existence of the two different physical ratios earn removal of u−v only on the present chart. No other factor of G is discarded.

## The complete rectangular intersection is finite and integral in both coordinates

Use the independent [carrier Segre S](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md). It has tridegree (42,18,18) and vanishes also on lost 3-by-4 carrier ranks. In either direction the nominal other-coordinate resultant of S and G has degree in that coordinate at most 18·15+18·15=540. Both bounds are attained at each of these complete specializations; the two univariate polynomials are equal there, not merely of equal degree.

|p|g mod p|degrees of all distinct u factors of Res_v(S,G)|
|---:|---:|---|
|1009|3|1,1,1,1,12,12,22,490|
|1013|4|4,4,12,12,14,32,96,366|

Suppose a solution with transcendental g existed. Work in ℤ[g] localized at the indicated maximal ideal. The original nominal Sylvester equations vanish at its u,v: specialization at a common finite root gives a kernel for the padded Sylvester matrices even when an input drops degree. The two degree-540 leading coefficients are units, so both u and v are integral after monic normalization. Thus the domain generated by the **actual pair simultaneously** is integral over this local ring, and we can extend its maximal ideal by lying over. Every possible residue pair lies among the full 540 intersections. Explicitly, for every irreducible displayed u factor we work in its finite field, with u the residue generator. The original S and G keep degrees exactly 18,15 in v there; their gcd is linear. It supplies one finite v and all its conjugates. Squarefreeness, finite leading degrees and the check in reverse order ensure no projective or pole branch is tacitly discarded. We do not assume any individual unnormalized tableau tap, weight or Legendre coefficient is integral here.

## What fails at every one of the 540 points

On every listed component the true *original carrier* cofactor for 1 is a unit. Hence each actual local height-3 clock a,d is the appropriate cofactor ratio, even if a putative generic branch was thought to lie at lost calibration rank. Both were obtained from the independent carrier, not from the new quartic cofactors. The two ordered height-4 clock reads, W=T₁₁=8! H_rearᵀN³H_front and both corresponding offdiagonal slopes are units as needed; the full original physical cases with coinciding middle clocks have not been assumed away.

Use the [explicit five-stage square test and its physical derivation](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md#two-complete-ordinary-proof-places), in each local orientation. The genuine height-2 tap has the value above. In the height-3 row solve the three true equations (row sum, parameter-free cubic, shifted defect); in the height-4 row include the fourth actual relation (c₄−c₃)H₄=ρN₄₃H₃. Both normalized prefix solving determinants, the actual H₃ and the first-four-row Volterra span test are units, verified separately at every component. Thus each tested stage value is forced and integral before its residue is used. Put R=CA−AC−A² in local coordinates. The four columns obtained by applying R to 1,c,c²,N²1 span the true local restriction of the grade-four zero-profile space when their first four rows are independent. The normalized Schur residual on row five for δ² is **nonzero on every component**: the five-row determinant is nonzero. This contradicts the ordinary law δ²∈F₄=R E₂. The independent normalized mirror test also fails on every component: diag(b)δ²/λ² lies in signed Z₄ by [actual weighted transport](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md), so after dividing each live coordinate by its own b the required square is that of its true normalized signed defect. The ordinary obstruction alone suffices.

Both complete places separately rule out a generic physical solution, not a particular characteristic-zero diagonal through the absence of a modular point at an unrelated embedding. For the finite-set conclusion, the finitely many order-eight polynomial conditions over ℚ and the true nonvanishing assumptions define a constructible tableau chart (clock and defect formulas are polynomial and copies of inverses can encode the open conditions). If its projection to the g-line were infinite, a component would dominate that line, producing a solution over an extension of ℚ(g), contrary to the above. Equivalently eliminate in the localized finitely generated coordinate algebra. Thus a nonzero univariate polynomial in g vanishes throughout the chart; no degree or full list of its roots is claimed.

## Replays

With python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu kernel.py` and independently `python3 -Bu direct.py`. The direct program uses three-site physical Lagrange polynomials and independently reconstructs all original coefficients of G on 17 complete integer g-slices. For the scaled degree-≤2 interpolants the coefficient at clock power i has g-degree ≤6−i for P and ≤2−i for D. Hence the raw H has g-degree ≤22 and division by g⁶ gives the required 16, justifying all 17 slices. The replay uses separately reconstructed rooted factorial pencils, two-axes elimination, Bézout in each remaining v fiber, direct perturbed-tap solves and the five-by-five determinants in both orientations. The Chinese-remainder representative of each entire square separation is coprime to the degree-540 projection. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [stock Init source](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineUnequalFinite.lean) and a public consumer. The four original modular Bézout identities, two places by two orientations, are checked coefficientwise in exact integer blocks with proved carry bounds, not by sampling or checksum. The tableau and specialization implications are source-level, not a newly formalized end-to-end HasOrder theorem.
