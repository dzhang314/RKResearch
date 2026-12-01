# Every width-ten order-eight strict SDIRK needs an actual active path of at least seven strict edges

Let A be triangular with common nonzero diagonal g over any characteristic-zero field, b the output, and assume ordinary RK order at least eight. Direct a strict edge i→j when i<j and Aⱼᵢ≠0. Call a stage *active for dependency* if it is an ancestor (possibly itself) of a stage with **nonzero individual output weight**. Thus an intermediate stage can be active even if its own bᵢ=0. Depth counts the number of strict edges on a path to a nonzero output.

**With at most ten stages the active dependency depth is at least seven.** Equivalently, at (or below) depth six at least eleven physical stages are required. In particular, no ten-stage candidate can have three pairwise vertex-disjoint zero immediate subdiagonal positions Nᵢ₊₁,ᵢ=0, where N=A−gI. All 35 such matching patterns are excluded. This result needs **no** first-defect assumption, positivity, distinct clocks, prescribed weight support or opening/rear law. It specializes to the [three particular broken links previously seen on a nine-site chart](../sdirk-eight-nine-site-star-cubic-star-seven-layer-excluded/README.md), but its proof does not use that chart, its interpolants, or its computer algebra.

The restriction is on a real candidate at the **unrestricted width ten**, not a change to the real stage interval **10–11**: methods with active depth seven, eight or nine remain unexcluded by this theorem.

## Tall and decorated paths pay for a nonzero sum

Write V for formal integration from zero to X, J=V−g Id, I for evaluation of V at 1, C=diag(c), and λₙ=I(Jⁿ1). Each word in N and C with total length d≤7 is literally paid when sandwiched between the actual output bᵀ and 1. Replace each N by A−gI; A is a unary tree extension and C appends a leaf at the root, and each resulting elementary weight has order ≤d+1≤8. The polynomial model is the same word in J and multiplication by X under I. See the [decorated-path scalar derivation](../../lower-bounds/characteristic-zero/sdirk-common-diagonal-nonlinear-cap.md#one-clock-on-the-full-path) and the [two-clock word arithmetic](../strict-sdirk-dependency-depth/COMMON-DIAGONAL-ONE-SLACK.md#1-paid-clock-words-and-the-one-hole-identity). This applies to linear combinations such as factors C−aI; each term is paid separately.

Assume active depth ≤6. Every summand of bᵀN⁷1 is zero, so λ₇(g)=0. This need **not** imply N⁷=0 on unobservable stages, and none is asserted. Now λ₆(g)≠0: the two genuine scalar polynomials 8!λ₇,7!λ₆ are coprime over ℚ by the [exact replays](certify.py). Their reductions modulo 11 have full degrees 7 and 6 and gcd one, so their rational Sylvester determinant is nonzero. Thus also bᵀN⁶1=λ₆≠0. This separately excludes depths ≤5 and ensures an **actual** contributing six-edge path. The value λ₆ is the sum of the last b times the product of literal edge coefficients, not the contribution of an arbitrarily selected longest path. No cancellation or sign assumption is being made.

## A singleton level has its paid clock, even with arbitrary branching

Restrict to the active ancestors. Give each a level equal to the maximal number of strict edges on a path from any active stage to it. Every strict edge among these stages strictly raises the level. A predecessor of an active stage by a nonzero edge is itself active, so the restriction omits no nonzero summand. Since each such stage can reach a nonzero output, the levels are between zero and six. The nonzero six-hop sum ensures all seven levels occur; a six-edge path to output must use **one vertex at every level** in that order, even when some edges on other paths skip levels.

For r=0,…,6, define aᵣ=g+r(1−2g)/6. The paid expression bᵀN^(6−r) C Nʳ1 marks ordinal r (starting at zero) along every six-hop path. Its target I(J^(6−r) X Jʳ1) is affine in r because [X,J]=V² commutes with J. At r=0 it is gλ₆+λ₇, and at r=6 it is (1−g)λ₆−λ₇ (integration by parts). Hence on the λ₇=0 locus the target is aᵣλ₆. If level r has just one stage, each summand marks the same actual clock; since their total is λ₆≠0, that clock equals aᵣ. At a level of larger width only the weighted path statement holds.

Seven nonempty levels with at most ten stages have at most three extra stages over one per level. At least four levels are singletons, and therefore **at least two interior levels** 1,…,5 are singletons. Denote any two by r<s.

## A paid five-hop word is identically zero as a physical path sum

Consider the literal two-clock word
```
bᵀ N^(6−s) (C−aₛI) N^(s−r−1) (C−aᵣI) Nʳ 1.
```
There are five strict edges and two marks, so its rooted components have grade at most seven. A nonzero five-edge summand uses six strictly increasing levels among 0,…,6, omitting exactly one level h (this includes starts above level zero or termination below level six). Its first mark is on its r-th vertex; its second is on vertex s−1. If h>r, the first is level r and contributes zero. If h≤r, the second is level s and contributes zero. This holds also for s=r+1: both factors then decorate the same physical vertex. Consequently **every individual summand vanishes**, even for nonadjacent singleton levels. Repeated physical clocks outside these singletons do not matter.

## The exact scalar target cannot vanish

Put
```
L(g)=8!λ₇(g)=1−56g+1176g²−11760g³+58800g⁴−141120g⁵+141120g⁶−40320g⁷,
P(g)=8−336g+4480g²−22848g³+40320g⁴−13440g⁵.
```
For every 0≤r<s≤6, let Kᵣₛ be the scalar model value of the displayed five-hop word. There is an **exact identity over ℚ[g]**:
```
36·8! Kᵣₛ = r(6−s)P(g) + 4(3−r)(3−s)L(g).
```
In particular the ten actual interior pairs do **not** simply have the same polynomial. Their reductions modulo L have the explicitly nonzero multipliers r(6−s). The endpoint multipliers vanish and are not used. Both L,P have unit leading coefficients modulo 11 in their original degrees 7,5, and their Euclidean degrees are 7,5,4,3,2,1,0 there. Hence their original scalar resultant is nonzero over ℚ and over any characteristic-zero field. From L(g)=0 follows P(g)≠0. As 0<r<s<6 gives r(6−s)≠0 and the factorial scalars are units, Kᵣₛ≠0, contradicting its physically zero expression. No assumption on the sign or number of real roots of L is needed.

For the matching corollary: each of the three vertex-disjoint forbidden consecutive pairs contributes at most one vertex to an increasing path. With ten stages the path can therefore contain at most seven vertices (six edges), contrary to the theorem. Equivalently, across exactly ten stages these triple matchings correspond to the 35 placements of three 2-stage blocks among seven ordered blocks.

## Replays and formal scope

`python -Bu certify.py` uses Python's standard library to apply formal integration in the two indeterminates X,g, verify all seven single-mark and 21 two-mark polynomial identities, the mod-11 gcds, and every omitted-level placement. `python -Bu direct.py` instead constructs literal words in the factorial basis Xʲ/j!, interpolates their degree-at-most-seven coefficient polynomials at eight distinct integers, checks two separate control points, and computes the **rational** Euclid gcd for all ten interior pairs. Each linear J or mark step adds at most one to the total degree in X,g, so the eight-point interpolation is exact before the two controls.

`python -Bu kernel.py` verifies the reproducible source of the [public stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8TenStageActiveDepthSeven.lean); `python -Bu stock.py LEAN EMPTY_DIRECTORY` builds it and imports every public theorem. Its grid checks integrate the actual divided-power words with the displayed 36·8! scaling, verify the ten degree-bounded scalar grids, the tall grid, both mod-11 Bézout identities, and every relevant skipped level. The ordinary RK word extraction and the active-graph interpretation are source arguments here, not an end-to-end native HasOrder theorem.
