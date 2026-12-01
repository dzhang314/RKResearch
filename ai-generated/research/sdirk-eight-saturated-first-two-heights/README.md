# Early graph heights at saturated strict SDIRK order eight, independent of depth and weight signs

Let a lower triangular Runge–Kutta tableau over a characteristic-zero field have ordinary order ≥8, a common nonzero diagonal g and at most ten physical stages. Put N=A−gI, c=A1, h=N1=c−g1, C=diag(c) and R=CA−AC−A². Edges are individual nonzero strict N entries, and heights are the maximum numbers of edges on incoming paths. An ancestor of a nonzero individual output contains all of its strict predecessors. Deleting every nonancestor therefore preserves the tableau on the retained rows and the order. The [nonsingular field floor](../../lower-bounds/characteristic-zero/nonsingular-two-sided-quadratic.md) requires at least ten retained stages; all ten physical stages are output ancestors. No inverse output weight and no positivity are used.

**Results.**

* There is a unique height-0 stage. Two height-1 stages cannot have the same clock; the shift h of each is nonzero. If height 1 consists of a single stage, height 2 also consists of a single stage whenever height 2 occurs. Its two possible strict taps are uniquely determined by g and the height-1 shift. Thus, at depth eight, the one extra stage cannot be a doubleton at height 2.
* If height 1 consists of two stages, their shifts u,v are distinct, nonzero and sum to 2g. Every true height-2 stage i has (N²1)_i≠0. If height 2 occurs, then **[A,R]N1=0 on the entire physical tableau**, a degree-four identity on this graph branch. If height 2 is a singleton, every height-3 stage has shift 3h₂/2. This conclusion does not divide by h₂ and allows h₂=0.
* At exact depth seven the [two-distinct-doubleton theorem](../sdirk-eight-depth-seven-two-distinct-interior-doubletons/README.md) consequently excludes the layout doubled at heights 1 and 3. In its three layouts doubled at 1 and one of 4,5,6, the singleton shifts at 2 and 3 obey the above ratio. At depth eight, doubling height 1 leaves all higher levels single and imposes the same ratio. None of these conclusions asserts a new unrestricted width floor.

## Saturation and separation of physical stages

Use E_j for the span of ordinary rooted stage columns through degree j, and F_j for those represented at that grade with zero polynomial profile. R is lower triangular with diagonal −g², injectively taking E_j into F_{j+2} because its continuous operation is xJ−Jx−J²=0. At grade k there are at least 1+min(k,7−k) scalar powers independent modulo F_k, by testing with monomials of complementary grade and the nonsingular rational Hilbert matrix. The tight nonsingular recurrence at width ten gives e₇=e₆=10, e₂=4 and F₄=R E₂. Explicitly, e₀=1; e₂≥3+e₀=4; e₄≥4+e₂; e₆≥2+e₄ and e₆≤10, so all these inequalities are equalities and dim F₄=e₂. Likewise e₁≥2, e₃≥4+e₁, e₅≥3+e₃ and e₇≥1+e₅ force e₇=10 and dim F₃=2. The [single-first-level note](../sdirk-eight-depth-seven-single-first-level/README.md) and [two physical pivots](../lower-triangular-rk-full-support-defect-rank/README.md) give on the original physical coordinates
```
h ⊙ d = β N d,      2N(h²)=N²h+h ⊙ (Nh),        d=Ac−c²/2.
```
At any height-1 stage with shift t the second physical pivot determines β=1+2t/g−t²/g². Indeed all its strict predecessors at height zero have d=g²/2 and only the total strict row sum is needed. Subtracting the two pivot values at distinct u,v gives u+v=2g.

Since E₇ is the whole coordinate space, no two stages can agree on every rooted stage column. Any two height-0 stages would do so: they have only the common diagonal as inputs. More generally, two stages with the same strict row on all other predecessors and zero entries into one another would have equal rooted stage coordinates. This follows by induction on degree: the coordinate product preserves equality, and the two A-rows on equal previous features differ only by their common diagonal acting on the respective already equal coordinates. Thus there is just one source. Every height-1 stage has the same single possible input, the source; its strict tap is its shift, which cannot vanish by height 1. Two equal such taps would be indistinguishable, hence the shifts are distinct.

## Singleton height 1: identical clocks actually force identical taps

Write t≠0 for its shift. Each height-2 child i must have a nonzero coefficient s_i from this singleton, and all other possible strict input is the source. At height 2 the parameter-free cubic identity forces h_i=2t. The first identity then gives, on each actual row separately,
```
s_i [2t−β(g−t/2)] = t(3t−2g).
```
This is the [literal singleton feed calculation](../sdirk-eight-depth-seven-single-first-level/README.md), which uses only these three physical rows and no depth premise. A zero bracket would force t=2g/3; at that value it equals 2g/27, nonzero. So all s_i are the same, and so are all taps 2t−s_i from the source. There are no other strict inputs, and height-2 vertices have no edges between one another. Two children would therefore be indistinguishable on E₇, which is impossible.

## Double height 1: no cancellation in any true next-level feed

For any height-2 stage write a,b for its strict coefficients from the two height-1 stages, allowing either to be zero but not both. Put Y=au+bv and Z=au²+bv². No other lower stage has nonzero h. The parameter-free identity reads 2Z=h_i Y, since (N²h)_i=0. If Y were zero, Z would also vanish. But Z−vY=au(u−v) and Z−uY=bv(v−u); since uv(u−v)≠0 this would force both taps to vanish. Thus (N²1)_i=Y≠0 for every such i. This proof is independent of λ₇, of how many height-2 stages are present and of which individual output weights are zero.

Now E₂=span(1,c,c²,N²1): ordinary degree-two powers and Ac supply these four columns since N²1=Ac−2gc+g²1. Their restriction to the source and both height-1 stages has kernel precisely the line spanned by N²1; the three nodes g,g+u,g+v are pairwise distinct and N²1 vanishes there. Since that line has nonzero evaluation at each height-2 stage, no nonzero E₂ vector vanishes through height 2. The restriction of R to the rows of these initial complete levels is an invertible triangular matrix, so the same is true of R E₂=F₄. But the column [A,R]N1 belongs to F₄: A and R lift the corresponding zero profiles at the claimed grades, and R(A N1) has zero profile. Moreover [A,R]=2NCN−N²C−CN² has at least two strict edges per term, and N1 adds another; this column vanishes through height 2. It must vanish globally.

Finally suppose height 2 has one stage with shift x and the above nonzero Y. Each height-3 stage has a nonzero edge k from that stage; denote its shift by z. In the three-edge expression [A,R]N1 only the path through consecutive heights 0,1,2,3 can contribute. The height-3 coordinate is k((2x−z)Y−Z). The earlier relation 2Z=xY gives k(3x−2z)Y=0, so 2z=3x. This used kY≠0, not x≠0. All other skipped coefficients in the original row are unrestricted.

## Verification

`python3 -Bu certify.py` with python-flint 0.9.0 directly builds the unnormalized physical three- and five-row matrices over the multivariate integer polynomial ring, including independent skipped feeds. It computes R,A and both sides of the scalar identities. The [stock Init.Grind file](../../lean/RKCert/ReviewedNative/SDIRK8SaturatedFirstHeights.lean) independently checks the pole, two-donor Vandermonde, and final mean identities. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the source and an independent public consumer. The flagged-space and tableau arguments are given above, not claimed as an end-to-end native HasOrder proof.
