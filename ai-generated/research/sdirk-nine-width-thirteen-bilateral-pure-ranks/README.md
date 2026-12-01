# Order-nine strict SDIRK at width thirteen: bilateral pure ranks and a single source and sink

Let F be a field of characteristic zero and (A,b) a triangular RK tableau of ordinary order ≥9 with fixed nonzero diagonal g and s≤13. All vectors below are **actual physical coordinates** over F. Write 1 for the vector of ones, c=A1, C=diag(c), B=diag(b), N=A−gI, U=Aᵀ and Y=I−C. No weight is inverted; support means **individual** weights, and none is assumed positive.

* The width is exactly 13. The dependency graph on all physical stages has exactly one source (stage 1) and one sink (stage 13); b₁₃≠0. Every stage lies on a literal path from the first to the last. These paths need not be longest.
* For the ordinary and signed word-pure dimensions t=dim K₃ and t′=dim K′₃ defined below, (t,t′) is one of (2,2),(2,3),(3,2). When t=2 the two true ordinary cubic identities below hold at **every row**. When t′=2 the true signed D(1) identity U b=Yb holds at every row, even at zero-weight stages.
* If t=3, t′=2 and K₃ contains a nonzero actual vector supported wholly on individually silent weights. In particular if all bᵢ≠0 then t=2, but the bilateral alternative, the signed implication and the graph theorem do not assume this.
* Even without assuming t′=2, the signed D(1) residual is a scalar multiple of R′b. At the terminal sink this determines the scalar, so U b=Yb **if and only if** c₁₃=1−g. No restriction on dependency depth is imposed in this packet. This theorem does not exclude real width thirteen.

## The actual signed and ordinary spaces

Eⱼ is the span of all words of length at most j in A,C applied on the left to 1. E′ⱼ is the span of all words of length at most j in U,Y applied on the left to the **actual b**, viewed as a column. A formal word combination on either side has scalar polynomial obtained from the seed 1 by replacing its primitive letter with Jf(x)=∫₀ˣf and its clock letter with Xf=xf. For the signed side the model variable is the reflected clock. Kⱼ⊂Eⱼ, K′ⱼ⊂E′ⱼ consist of actual vectors which **admit** a formal combination of the indicated grade whose polynomial is identically zero. This is the image of a formal kernel; no uniqueness is initially assumed. The order hypothesis pairs any such two actual word combinations of grades totalling ≤8 by ∫₀¹ f(x)h(1−x) dx. Concatenate the ordinary words inside bᵀ(·)1, use that each primitive or clock costs one actual rooted extension, and transpose formal J using its upper-limit adjoint. Reflection converts that adjoint back to J and the physical letter Y to the reflected X. See the [characteristic-zero floor](../../lower-bounds/characteristic-zero/nonsingular-two-sided-quadratic.md) for literal word-to-order transfer and rational Hilbert nondegeneracy. In particular Kⱼ⊥E′₈₋ⱼ and K′ⱼ⊥E₈₋ⱼ in unweighted ordinary coordinate pairing.

Set R=CA−AC−A², R′=YU−UY−U². **R′=Rᵀ**: Y=I−C, giving −CAᵀ+AᵀC−(Aᵀ)². Both are triangular in their respective orders with every diagonal entry −g²: the clock commutator has zero diagonal for an arbitrary diagonal clock, and (A²)ᵢᵢ=g². Both are invertible. As XJ−JX=J² in the formal polynomial model, they inject Eⱼ to Kⱼ₊₂ and E′ⱼ to K′ⱼ₊₂. In particular the reflected calculation nowhere assumes that U,Y,b form a normalized forward RK tableau.

For j≤8 put hⱼ=1+min(j,8−j). On either side the first hⱼ powers of its clock are independent modulo its pure space: pair with opposite powers through grade hⱼ−1. The test matrix is the usual rational Hilbert Gram after an invertible binomial basis change x↦1−x. The complementary-grade budget is respected. Thus eⱼ=dim Eⱼ≥hⱼ+eⱼ₋₂, with e₀=1 (and likewise for e′). For even j the sequence is at least 1,4,9,12,13. The ambient ceiling 13 forces equality at every even index, on both sides. In particular K₂=R E₀ and K′₂=R′E′₀ (rank one); K₄=R E₂ and K′₄=R′E′₂ (rank four). This also recovers full E₈=E′₈=F¹³, without a graph premise.

At grade three the four formal power probes span all possible polynomial profiles, so e₃=4+t, e′₃=4+t′. The grade-one flags have dimension ≥2, and R,R′ give t,t′≥2. At grade five, e′₅≥4+e′₃=8+t′; it is enough that four probes are independent modulo K′₅, not that all grade-five witnesses are unique. Also E′₅ annihilates K₃, so t+t′≤5. The stated ordered list follows.

## The signed late identity and the terminal column

The signed degree-one vector ξ=U b−Yb belongs to K′₁: J1=X1. If t′=2, R′E′₁⊂K′₃ gives e′₁≤2, while two clock probes are independent modulo K′₁. Hence K′₁=0 and ξ=0. For arbitrary t′, ξ∈K′₂=F·R′b. The latter generator is nonzero since bᵀ1=1 and R′ is invertible. Write ξ=εR′b.

A vertex outside the ancestor set of the nonzero weights has zero coordinate in every signed word. This follows by induction: Y acts diagonally and U coordinates only read the stage itself and its strict original successors, none of which can reach a nonzero weight from an inactive vertex. But E′₈ is full dimensional, so all stages are ancestors. Every graph sink j is therefore individually live. On each such sink, (Uz)ⱼ=g zⱼ for **every** vector z, and (Yz)ⱼ=(1−cⱼ)zⱼ. Thus (R′b)ⱼ=−g²bⱼ independently of its clock, while ξⱼ=(g−1+cⱼ)bⱼ. Cancelling this sink's nonzero weight gives cⱼ=1−g−εg² for *every* sink.

If j and k were two sinks, their signed starting entries are bⱼ,bₖ. Applying any generator multiplies these two coordinates by the same scalar, either g for U or 1−cⱼ=1−cₖ for Y. Hence every word and every linear combination satisfies bₖzⱼ=bⱼzₖ, impossible on E′₈=F¹³. There is precisely one sink, necessarily chronological stage 13, and ε=0 iff c₁₃=1−g. This proof allows zero original b on any nonsink. Likewise all sources have c=g and are multiplied at their coordinates by the same g under A or C; their initial coordinates are both 1. Two sources contradict full E₈. The unique source is stage 1. Extending literal edges of the finite acyclic graph in both directions now places each stage on a path between these two physical endpoints, not necessarily a longest one.

## Ordinary two-pivot identities and the singular alternative

Put d=Ac−c²/2 and e=Ac²−c³/3 (coordinatewise powers). Then d,Nd,(C−gI)d,3e−2(A+C)d all admit true pure-word representations through grade three. The abscissae cannot all equal g since the moment matrix of 1,c is nonsingular. Let i be the first row with cᵢ=g+τ≠g. On every preceding row c=g and d=g²/2: its strictly lower row sum in N is zero. At stage i its earlier taps sum to τ so
```
(Ac)ᵢ = g(g+τ)+gτ,      (Ac²)ᵢ=g(g+τ)²+g²τ,
(A²c)ᵢ=g(g²+2gτ)+g²τ,   (Nd)ᵢ=τg²/2.
```
Thus d and Nd are independent on coordinates 1,i: d₁=g²/2≠0, (Nd)₁=0. If t=dim K₃=2, these two evaluations detect the whole of K₃. More explicitly, with first shift τ and β=(g²+2gτ−τ²)/g², the above four values and the first row give
```
(C−gI)d=β Nd,                2Ac²=A²c+C Ac .
```
Indeed the difference in the second is half the pure combination 3e−2(A+C)d, which is zero at both pivots. The first identity uses only the nonzero g² for its definition of β. These conclusions are global equalities on all actual stages, independent of output support.

For any u∈K₃ and v∈E₅ the ordinary rooted product u⊙v has a zero formal profile at grade ≤8: merging the two actual stage-tree roots sums grades and multiplies profiles. Thus ⟨Bu,v⟩=0. This is an ordinary product argument, not an assertion of a similar signed product rule. Since e₅≥8+t, dim BK₃≤5−t. Consequently dim(K₃∩ker B)≥2t−5. In the t=3 branch there is a nonzero vector supported only on rows with bᵢ=0, and t′=2 already forces signed D(1). Conversely absence of such a nonzero supported vector, in particular all weights being live, forces t=2.

## Replay and scope

`python3 -Bu certify.py` uses exact rational elimination for the Hilbert matrices, the integer rank inequalities, symbolic first-pivot and arbitrary two-clock sink calculations. `python3 -Bu direct.py` independently tests all pivot coefficients using a degree-bounded grid in two variables on literal physical matrices with cancelling early taps and obtains the reflected Hilbert determinants from the exact beta integral by permutation expansion. The finite [portable module](../../lean/RKCert/ReviewedNative/SDIRK9BilateralPureRanks.lean) certifies the rank bookkeeping and the cleared original polynomial identities, not a full native derivation from HasOrder. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` compiles it and imports all public receipts. The physical rank and signed reachability arguments are the source proof above.
