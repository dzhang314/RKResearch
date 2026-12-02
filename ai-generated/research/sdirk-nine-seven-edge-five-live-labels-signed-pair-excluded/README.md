# Five individually live clock labels are impossible at signed cubic rank two

For an actual order-nine strict SDIRK tableau of width at most thirteen and exact active depth seven over a characteristic-zero field, write k,k′ for the forward and reverse singleton heights. **If the signed cubic pure rank is two, there are at least six distinct clock labels among the stages with nonzero individual bᵢ.** The same six-label minimum holds without any odd-rank hypothesis if k=6. This does not in general say there are six *nonzero pooled masses*: with more than five individually live clock labels an entire label can cancel, including a possible terminal pool.

## Anchoring an exact five-node quadrature

The [height profile](../sdirk-nine-width-thirteen-seven-edge-profile/README.md) supplies a nonzero common diagonal g with q=(1/g−2)/7 of original irreducible degree eight. Irreducibility and the defining D are certified in the [first-slack arithmetic](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md) and are unconditional for this depth-seven profile. The [signed identity and structural facts](../sdirk-nine-width-thirteen-bilateral-pure-ranks/README.md) give the individually live terminal at c*=1−g and D(1): Aᵀb=(I−C)b (here the known terminal abscissa forces the latter even at signed cubic rank three).

By the degree-eight output moments the rational Hilbert pairing on degree≤4 is nonsingular, so there must be at least five distinct nonzero pooled sites. If there are exactly five *individually live* labels, each remains nonzero after pooling and c* belongs to these five. More generally, any exactly-five-pooled rule whose terminal pool survives obeys the same conclusion about its **pooled** sites. The [slack/support proof](../sdirk-nine-seven-edge-slack-and-support/README.md) gives its nodal quintic up to scalar:

    P_g(X)=H₅(X)H₄(1−g)−H₄(X)H₅(1−g),

where H₄,H₅ are the shifted Legendre polynomials on [0,1]. Indeed multiplying the nodal degree-five polynomial by each cubic costs only degree eight. The resulting four orthogonalities leave span(H₄,H₅); the value at 1−g fixes the ratio, with H₄(1−g) an original unit. The flags count does not assume positive or distinct individual weights.

The original arithmetic proves that P_g vanishes at none of the seven earlier nominal clocks g(1+jq), j=0,…,6. In particular g cannot be a pooled site when there are exactly five and c* is pooled. This also follows from reflecting H₅ (odd) and H₄ (even): g and 1−g would force H₅(g)=0, not possible on D. In the exactly-five-**individually-live** case, *every* stage with any of those seven numerical clocks must be individually silent. For k=6 its true height-six singleton has nominal clock g(1+6q) and reverse height one (it lies on a longest path). Such a stage is individually live by the next paragraph, contradiction. The same argument alone handles k′=1.

## The true signed pair

Set M=Aᵀ/g−I, h′ᵢ=(1−cᵢ)/g−1 and H′=diag(h′). D(1) means Mb=H′b. The unique reverse source is the terminal sink s, with h′ₛ=0 and bₛ≠0. To see this on true reverse heights, every stage reaches a nonzero weight, and for an original edge i→j the longest-to-live height decreases strictly. A reverse-height-one stage i has at least one outgoing edge, and its only possible strict successor is s. Therefore h′ᵢ bᵢ=Mᵢₛ bₛ≠0: both its weight and shift are nonzero. If reverse height one is a singleton, its forced signed shift is q, giving physical abscissa 1−g(1+q)=g(1+6q), already excluded.

Otherwise its two individual rows have different nonzero shifts u′,v′. Under signed cubic pure rank two define

    d′=(I+M)((I+H′)b)−(I+H′)²b/2.

This signed quadratic has zero model; Md′ and H′d′ are signed zero-profile word columns of grade at most three. At s, d′ₛ=bₛ/2≠0 and (Md′)ₛ=0; at either first donor i, (Md′)ᵢ=h′ᵢbᵢ/2≠0 and d′ᵢ=bᵢ(1+2h′ᵢ−h′ᵢ²)/2. Thus d′ and Md′ are independent and span the signed cubic pure space. H′d′ vanishes at s, so has to be a single multiple of Md′. The ratio at each first donor is 1+2h′ᵢ−h′ᵢ². Subtracting the equal values and using u′≠v′ gives u′+v′=2. In particular the **two individually live physical first-neighbour clocks** have sum 2−4g. No signed Hadamard products or normalization by an arbitrary bᵢ are used.

The exact polynomials P_g(X) and P_g(2−4g−X) are coprime over the whole Q(q) diagonal field. Their Euclidean degree sequence is 5,5,4,3,2,1,0, and the original code constructs and multiplies the Bézout cofactors back to one. Hence these two physical clock labels cannot both be among the anchored five pooled sites. This excludes five individually live labels for signed rank two. If there are exactly five *pooled* nodes with terminal pool nonzero but more individually live labels, the valid weaker conclusion is that at least one of the two live reverse first-donor labels is wholly cancelled, not that such a tableau is impossible.

## Checks

`python3 -Bu certify.py` with python-flint 0.9 verifies the complete original Bézout equality and all seven earlier fixed-clock units. `python3 -Bu direct.py` (stdlib) independently builds the shifted polynomials from binomial coefficients and evaluates complete 10×10 Sylvester determinants at two good places (349,383); these residue calculations are controls, not a premise for the characteristic-zero result. `python3 -Bu kernel.py` checks the [portable receipt](../../lean/RKCert/ReviewedNative/SDIRK9FiveLiveSignedPair.lean); `python3 -Bu stock.py LEAN NEW_EMPTY_DIR` builds a separate public importer. These are arithmetic checks, not a native end-to-end order theorem. No new stage bound is claimed.
