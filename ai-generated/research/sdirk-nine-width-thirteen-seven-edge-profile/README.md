# Order nine, active depth seven: five distinct-clock interior pairs at width thirteen

Let a lower triangular Runge–Kutta tableau over a characteristic-zero field have ordinary order at least nine and common nonzero diagonal g. Set N=A−gI, c=A1, C=diag(c). A strict edge i→j is an **individual nonzero** Nⱼᵢ; a stage is graph-active if it has a path to a stage of nonzero **individual** output weight (including a path of length zero). A path's length is its number of strict edges.

**There is an actual output-ended path of at least seven edges. If there is no output-ended path of eight or more edges and the width is at most thirteen, there are exactly thirteen graph-active stages. The eight true incoming heights consist of one stage at each endpoint, one stage at a single interior height k∈{1,…,6}, and two stages with different physical abscissae at each of the five other interior heights. Over the reals there are exactly eight possible positive diagonal roots before these further constraints.** No assertion that all thirteen output weights are nonzero, that every stage lies on a longest path, or that any of the eight roots is actually attained. No conclusion at greater depth or change to the 13–14 interval.

## Genuine paths and one paid mark

For a physical word in N,C of length at most eight between bᵀ and 1, replace N by J−gI and C by multiplication X, then integrate from 0 to 1 (write I for that final integration, Jf(x)=∫₀ˣ f). This is a consequence of the true rooted order: A raises one unary root and multiplication by c appends a leaf to the root, costing one grade each. See [the native word adapter](../../lean/RKCert/ReviewedNative/ScalarWordMoments.lean) or the [source derivation](../../lower-bounds/characteristic-zero/sdirk-common-diagonal-nonlinear-cap.md). In particular λⱼ=bᵀNʲ1=Σₘ binom(j,m)(−g)ʲ⁻ᵐ/(m+1)! for j≤8. The original polynomials, in ascending order, are
```
L=9!λ₈=[1,−72,2016,−28224,211680,−846720,1693440,−1451520,362880],
M=8!λ₇=[1,−56,1176,−11760,58800,−141120,141120,−40320].
```
If any eight-edge (or longer) path to a nonzero weight exists, its final seven edges already give the first assertion. Otherwise every summand of bᵀN⁸1 vanishes, hence L(g)=0. The original L and M reduce with full degrees 8,7 modulo 11 and have gcd one there. Their rational resultant is nonzero, so over every characteristic-zero field M(g)≠0. The nonzero **sum** bᵀN⁷1 contains some product of seven original nonzero taps times a nonzero individual output. This excludes smaller depths; no nilpotence claim on unobservable vertices or assumption about path cancellations is needed.

Every strict predecessor of an active stage is active. On these ancestors let f(i) be the maximum length of any incoming path to i. It is at most seven, and along each strict edge increases by at least one. Thus every contributing seven-hop path hits the eight heights in sequence. Let aᵣ=g+r(1−2g)/7. Writing Jg=J−gI, the exact identities for 0≤r≤7 are
```
7·9! I(Jg^(7−r)(X−aᵣ) Jgʳ 1)=(7−2r)L.
```
On L=0, if all vertices at height r have equal clock c*, the path sum on the left is 7·9!(c*−aᵣ)λ₇. So c*=aᵣ. This works for every monochromatic level, not just a single row.

## Two monochromatic interior heights cannot coexist

For r<s let Kᵣₛ be the scalar value of the true paid word
```
bᵀN^(7−s)(C−aₛI)N^(s−r−1)(C−aᵣI)Nʳ1 .
```
It has six hops and two marks. For nonzero literal paths its seven vertices have strictly increasing heights among the eight 0,…,7. If the omitted height is above r, the first mark is at height r; otherwise the second is at height s. This includes a skipped start, skipped endpoint and s=r+1 (two marks on one row). If r,s are both monochromatic the word vanishes, summand by summand. But the exact identities over ℚ[g] are
```
49·9! Kᵣₛ = 9r(7−s)P(g)+(7−2r)(7−2s)L(g),
P=[1,−56,1088,−9184,33936,−47040,13440].
```
For the fifteen true interior pairs, r(7−s)≠0, and P,L have full degrees 6,8 and gcd one modulo 11. Thus the marked target is nonzero. This proves at least five of the six interior heights are not monochromatic. The eight nonempty heights then require ≥8+5=13 active stages. At width ≤13 this saturates *each* count: those five heights have exactly two different clocks and every remaining height consists of one physical row.

Finally L changes sign across each open rational interval (i/1000,(i+1)/1000) for i=40,57,82,122,192,338,722,2442. Exact homogeneous endpoint readings are in the replay; the eight disjoint brackets exhaust the degree. The independent literal replay also computes the rational Sturm counts. This is a necessary diagonal list in the exact-seven-hop geometry only.

## Separate reflected coverage corollary

On the same graph, let r(i) be the maximum length of a path **from i to a stage with nonzero b**. Every active i, including those with bᵢ=0, has such a path; a zero-edge candidate is allowed when bᵢ≠0. In the reversed graph the literal starting vector is b and the terminal row is 1ᵀ, the strict matrix is Nᵀ and the clock is Y=I−C. No division by b occurs. The word model is again J−gI and multiplication by X: transpose the ordinary scalar pairing and change physical integration variable x to 1−x. Indeed the adjoint of J under ∫fg is f↦∫ₓ¹f, taken to J by this reflection, and 1−x becomes x. Every reverse summand starts at an original nonzero individual b, edges increase r, and the maximum reverse path depth is the same seven. Applying the preceding proof to this literal model gives the same eight-height size profile in r, with some singleton interior index k′. No assertion that the transposed matrix and Y themselves form an RK tableau is involved.

For each i a longest incoming f(i)-path and longest outgoing r(i)-path concatenate to an actual path to a nonzero output. Their vertices do not overlap away from i, by chronology. Hence f(i)+r(i)≤7. Summing gives (49−k)+(49−k′)≤13·7, or k+k′≥7. Equality holds exactly when every i has f(i)+r(i)=7, and then the concatenation **constructs** a seven-hop path through each i. No such conclusion is drawn from graph activity alone; in general r is not assumed to be the complement of f.

## Verification

`python3 -Bu certify.py` checks all formal bivariate polynomial identities, both degree-preserving reductions, all real brackets, and every physical omitted-level position. `python3 -Bu direct.py` instead expands each word literally into all choices of scalar identity, X or J and reconstructs its polynomial from a degree-bounded grid, then obtains the rational Euclidean and Sturm certificates. Each compensated mark and each shift increases total degree in x,g by at most one: each marked word has g-degree at most eight, justifying the grid. Two outside control points are checked. Both scripts use only the Python standard library.

The [portable certificate](../../lean/RKCert/ReviewedNative/SDIRK9SevenEdgeProfile.lean) verifies the exact tall/marked grids, both small Bezout witnesses, the signs and the skipped-level indexing. `python3 -Bu kernel.py` verifies its source; `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds it and imports its publicly visible receipts. The physical tableau and dimension arguments above are source-level, not an end-to-end HasOrder theorem.
