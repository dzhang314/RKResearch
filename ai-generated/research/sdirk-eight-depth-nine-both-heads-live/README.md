# Depth nine: both true accelerated quadratic heads are nonzero at their fourth stage

Suppose a lower triangular tableau of at most ten physical stages over a characteristic-zero field has ordinary order at least eight, common nonzero diagonal g, and exact active dependency depth nine. The entire tableau is one consecutive live ten-stage chain; skipped taps may coexist, and individual interior output weights may vanish. In each orientation use its [actual accelerated quadratic H](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md). **Both heads are zero through height 2 but nonzero at height 3.** In particular, in original coordinates the central coupling
```
8! H_rearᵀ N³ H_front ≠ 0
```
is nonzero: only the consecutive path from height 3 through 6 contributes and the two indicated endpoints and its three true taps are live. The theorem neither excludes depth nine nor changes the real stage interval 10–11.

## If a head loses height 3, its normalized ratio is 1 or 2

Choose either orientation with strict matrix N, clock matrix C, initial column z, and terminal row r. Forward these are the original strict matrix, clocks, ones and bᵀ. In reverse, in reversed physical ordering, they are the transposed strict matrix, reflected clocks, original unnormalized b, and ones. Write A=gI+N, n=N/g, h=(C−gI)/g. The true relation nz=hz holds in both orientations (signed D₁ in reverse). Every consecutive tap and the starting z₀ are nonzero. In particular z₁≠0 by D₁; the shift u=h₁ is nonzero. The first three singleton clocks have shifts 0,u,2u by [forward](../sdirk-eight-saturated-first-two-heights/README.md) and [signed reverse](../sdirk-eight-saturated-signed-reverse-heights/README.md) saturation. Use
```
β=1+2u−u²,       t=3u−2,       K=4u−β(2−u),
H=2t(C−g(1+u)I)Nz−2K N²z,
φ(y)=2P_u(y)=(u−1)²(u−2)y²−2gu(2u−1)(u−2)y+2g²u²(u−1).
```
H starts at height ≥3 and is not the zero vector: its scalar profile φ is nonzero for any allowed g,u, and rational Hilbert nondegeneracy detects it. The true grade-two feature space E₂ (signed W₂) has dimension four. Its restriction to heights 0,1,2 has rank three: z,Cz are independent on 0,1 and (n²z)₂≠0. Thus H spans its kernel on these three coordinates. If H₃=0, every degree-two column zero through 2 is also zero at 3. By the saturated F₄=R E₂ (signed Z₄=R W₂) with lower triangular R=CA−AC−A², diagonal −g², this implication holds on the zero-profile space of grade four too. The actual grade-four zero-profile column [A,R]Nz starts at height 3. Its height-3 coordinate is the product of z₀ and the three consecutive taps times 2c₂−c₁−c₃ (up to overall sign). Hence h₃=3u.

Write Yⱼ=(n²z)ⱼ, k=n₃₂. The true cubic laws give hd=βnd, 2nh²z=n²hz+hnhz for d=z/2+hz+nhz−h²z/2, the normalized grade-two defect. Collecting terms using nz=hz gives 2h(h²−2h+(β−1)I)z=[(4+β)h−4βI]n²z−3βn³z. This is the [global cubic identity](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md); its derivation, unlike the application there, does not require height 1 double. From H₂=0 we have K Y₂=2t u²z₂. In particular t≠0 since at u=2/3, K=4/27 and Y₂≠0. From H₃=0 we have K Y₃=6t u²z₃. The other two true row-3 equations reduce to
```
uY₃=k(4u²z₂−Y₂),
24u²(2u−1)z₃=[3u(4+β)−4β]Y₃−3β kY₂.
```
For the first, Y₃=u(n₃₁z₁+2kz₂); evaluate 2nh²z−hnhz=kY₂ on this row. These four linear equations in kz₂,Y₃,z₃,kY₂ imply
```
{[3u(4+β)−4β]t−4K(2u−1)}(2K−t)−3βu t²
       =2u⁴(u−2)(u−1)²=0.
```
Here k,Y₂,u,t are all nonzero. Neither z₂, z₃ nor K was divided out. Hence u=1 or u=2. In the ordinary lost orientation only, z=1 and K=2t at both values. Reading H₂,H₃ and the first row-3 equation gives Y₂=u², Y₃=3u², n₂₀=n₂₁=n₃₀=n₃₁=n₃₂=u; n₁₀=u by its row sum. Thus the first four ordinary defects equal g²[1/2+j(u−u²/2)], j=0,1,2,3, each nonzero.

## The next site is live and its clock fixed

If H also vanished at height 4, it would start at ≥5. Five strict/centered-mark slots with any subset of the three initial singleton marks at heights 5,6,7 would then end beyond 9, giving the very same L=K₀₁=K₁₂=0 of the [original five-slot elimination](../sdirk-eight-depth-eight-double-first-live-long-norm/README.md). That elimination needs only the grade-two scalar profile, the three distinct *sites* (not distinct clocks), and the promoted starting support. Both nominal resultants' complete original gcd is g¹⁸, contradicting g≠0. Thus H₄≠0.

For u=1, φ=2gy satisfies (y−2g)φ=2(J−g)φ where J denotes integration from 0. For u=2, φ=8g² satisfies (y−g)φ=(J−g)φ. These yield the true identities (C−qI)H=τNH for (q,τ)=(2g,2),(g,1), respectively: the difference has zero grade-three profile, vanishes below 4, and the true grade-three zero-profile space spanned by d,Nd is detected at its first two coordinates. At height 4 itself this forces c₄=q.

## Two original eliminants

Starting at 4, five slots remain to the end at 9. The four singleton marks at heights 5,6,7,8 are the relative positions 1,2,3,4. Their rank-one covariances a|c,a|d,b|d,a|cd,ab|d and vanishing raw binary cubic resultant give exactly [Θ₃(g,u)](../sdirk-eight-depth-eight-double-three-five-finite-diagonals/README.md) (the old missed *first* slot). This indexing uses support rather than a transferred double. All zero raw maps are retained.

Let v be the actual nonzero initial ratio at the opposite end, whose H_vᵀ is zero on selected-orientation heights >6. Write W(w)=8! times its true read on wH, with scalar endpoints φ_v(1−y), φ_u(y) and word written in input-first order. From start ≥4 three slots advance past 6, including physical centered marks at heights 5 and 6 in slots 1,2. Put D=W(NIN)=W(NNI), X=W(NCN), Y=W(NNC). Then
```
M=W(NNN)=0,  D c₅=X,  D c₆=Y,
F=D²W(NCC)−D[XW(NIC)+YW(NCI)]+XYW(NII)=0.
```
No division by D in necessity. The original nominal 3-by-9 resultant T=Res_v(M,F) vanishes: the common finite root gives a nonzero monomial vector for its padded Sylvester matrix even if specialized degrees drop or either polynomial vanishes identically. The exact original gcd with Θ₃ (up to constant), including every factor, is:

|u|degrees Θ₃,T in g|gcd|cubic f₃, ascending|
|---|---|---|---|
|1|162,72|g³⁶ f₃² f₁₂|−1,21,−105,105|
|2|204,90|g⁵⁴ f₃² f₁₂|−1,18,−72,48|

The complete irreducible f₁₂ for each u and all four original factors are in [places.json](places.json). Strict g excludes only the displayed g-power.

## Physical reconstruction on each original diagonal field

|u|degree of f|p|simple residue g|all surviving v-factor degrees|
|---|---|---|---|---|
|1|3|89|20|2|
|1|12|89|59|1|
|2|3|83|12|1,1|
|2|12|83|35|1|

For each irreducible f this full-degree simple residue defines a place of ℚ[g]/(f) (invert the leading coefficient; lift the simple root p-adically). Extend its valuation to the field of the putative tableau. The original M has degree at most three in v and retains degree three at this place, so every finite v solving it is integral there. Its residue is a root of the full gcd(M,F) listed in the table. Nonzero denominators 2,…,8 and every extension factor are accounted for. D is a unit on each factor and the six true selected-orientation suffix clocks
```
q, X/D, Y/D, 1−g(1+2v), 1−g(1+v), 1−g
```
are integral and pairwise distinct there. The final three are known by the opposite oriented singleton laws, without equating raw readings. This argument covers every characteristic-zero embedding of each irreducible diagonal, not just a selected real root.

Restrict to the true suffix 4,…,9, locally indexed 0,…,5. Let pⱼ be the row rN^(5−j) restricted there; it is zero above j. The physical products wⱼ(i)=pⱼ(i)Hᵢ in its first j+1 coordinates are determined by their j+1 distinct-clock moments: the k-th read rN^(5−j)CᵏH costs grade ≤2+5−j+k≤7, and H vanishes below the suffix. Their computed diagonal pivots wⱼ(j) are all units. Also every individual endpoint product ωᵢ=w₅(i)=rᵢHᵢ is a unit. In particular rᵢ and Hᵢ are nonzero in the original field before using their ratios. For the locally normalized true strict matrix N̂ᵢⱼ=NᵢⱼHⱼ/Hᵢ, the triangular recursion wⱼ N̂=wⱼ₋₁ determines its entire block from integral quantities and unit pivots. No integrality of the unreconstructed tableau, rᵢ or Hᵢ separately is assumed. On the opposite oriented prefix its true normalized strict matrix is
```
N#ᵢⱼ=(ω_(5−j)/ω_(5−i)) N̂_(5−j,5−i),   c#ᵢ=1−c_(5−i).
```
For a signed lost head, r=1 and this is the actual ordinary prefix; for an ordinary lost head, r=bᵀ and it is the actual signed prefix normalized by its six individually nonzero original weights. It has the correct row sums c#−g in both cases.

Form A#=gI+N#, R#=C#A#−A#C#−A#², d#=A#c#−(c#)²/2 on these six stages. The four columns R#(1,c#,(c#)²,(N#)²1) are independent on the first four rows at every residue. They cannot span (d#)²: the residuals on **both** remaining rows are nonzero for every one of the five extension factors. The direct replay independently finds the two nonzero 5-by-5 minors. Thus these are genuine field obstructions in the original locally normalized coordinates.

* If the signed head was lost, ordinary (d#)² belongs to the true F₄=R E₂, whose four-dimensional E₂ is spanned by the indicated four locally independent input columns. Contradiction.
* If the ordinary head was lost and Bd≠0, [singular-weight mirror duality](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md) gives Bd=αd′ with α≠0 and B(d²)/α² in signed Z₄=R′W₂. On just these six individually live weights, normalize by b: the column becomes precisely (d#)², again impossible. This does not square arbitrary signed words.
* If the ordinary head was lost and Bd=0, its four earlier physical defects were individually nonzero. Their four output weights vanish. Both ordinary integrals of yᵏ∏(y−cᵢ), over the six remaining sites and k=0,1, are separately nonzero at every one of the five possible places. The tableau read would be zero; degrees 6,7 are paid by order eight. This contradicts ordinary quadrature and exhausts also singular B.

## Independent replays

With python-flint 0.9.0, run `python3 -Bu certify.py`, `python3 -Bu kernel.py`, and separately `python3 -Bu direct.py` in this directory. The primary builds the polynomials over ℤ first and replays every field/place, Vandermonde pivot, separate endpoint product, square residual and nodal integral. The literal route checks the raw physical prefix determinant, constructs Θ with the independently sourced four-clock Bézoutian, and reconstructs T from 115 full v-degree 3/9 integer specializations (bounds deg_g M≤7, deg_g F≤17, hence deg_g T≤114). It then uses direct Lagrange reads, signed endpoint matrices, and separating minors on both extra rows. `kernel.py` compares the finite-field witnesses to the [portable Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineBothHeadsLive.lean), which checks all five left separators and both ordinary nodal values on each. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the public source and a distinct consumer. See [four-stock.txt](four-stock.txt) for four release checks. The tableau and original-resultant transfer above are a source proof; the whole result is not claimed native from HasOrder.
