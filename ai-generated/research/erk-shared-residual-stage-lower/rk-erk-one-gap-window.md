# One skipped coordinate strengthens the large-order ERK lower bound

Independently reviewed written proof strengthening the [Lean certificate at the preceding revision](https://github.com/dzhang314/RKResearch/tree/19dfa3f24623ad1cf3a3c5204c157f29810745fc/ai-generated/research/erk-shared-residual-stage-lower/native/layers). This stronger bound is not yet verified in Lean. The existing strictness premise suffices; no real-closed, ordered, infinite-field, or distinct-clock hypothesis is added.

**Ordinary result.** For every p≥14, a strictly explicit denominator-cleared order-p tableau over any nonzero commutative unital ring needs at least

    2p−5 + Σ_{k≥3, 8k²−4k≤p} (p+2−8k²+4k)

stages. The existing result uses 8k²−2≤p and p+4−8k² in the sum. The gain comes entirely from the cut used to select the polynomial test rows and columns, not from a new reverse case.

## 1. A strict cut, with one unused stage

Use zero-based coordinates 0,…,N−1. P_a denotes indices <a and Q_a those ≥a. Let B be strictly lower triangular, let T be arbitrary, and put G=I−BT. For 1≤a≤N,

    rank T[P_(a−1), Q_a] + 1 ≤ rank G[P_a, :] ≤ rank G.       (1)

To prove this, take a vector u in the left kernel of G[P_a,:], extended by zero outside P_a to the row u~. The equation u~G=0 gives u~=(u~B)T. Because B is strictly lower triangular, u~B is supported on P_(a−1), not just P_a: all possibly nonzero entries of u~ have index ≤a−1, so their products into columns ≥a−1 vanish. Restricting u~=(u~B)T to Q_a shows that u maps to the left kernel of T[P_(a−1),Q_a] via u~B. This map is linear and injective, because u~ is recovered by right multiplication by T. Rank-nullity on its source domain of dimension a and target domain of dimension a−1 proves (1). The endpoints a=1 (no target rows) and a=N (empty target suffix) are valid. We do not assert (1) at a=0. Crucially, (1) bounds only the cut omitting index a−1, not the full cut T[P_a,Q_a].

For a compressed band of defect budget g, use the **same** B, T and X as in the existing proof: the primitive matrix, transported divided-power derivative and diagonal clock. BandRank.lean already gives rank G≤g+1 and rank(I+XT−TX)≤2g+1 (CompressedBand.bandPrimitive_rank and bandDisplacement_rank). Thus every one-gap cut in (1) has rank at most g.

## 2. Use one unused coordinate between successive blocks

Let k≥1 and suppose g≤k−1. If N≥4k²−2k+1, take 2k ordered blocks. First and last have k coordinates, the 2k−2 interior blocks have 2k−1 each, and exactly one unused coordinate separates consecutive blocks. The total width required is

    2k + (2k−2)(2k−1) + (2k−1) = 4k²−2k+1.

If N is larger, any trailing coordinates may remain unused. For each block I, let Earlier(I) and Later(I) be the unions of the other chosen blocks earlier and later than I; neither includes the gaps. The matrix T[I,Later(I)] is a submatrix of a one-gap cut, using a one past the right gap index. The matrix T[Earlier(I),I] is a submatrix of a one-gap cut, using a equal to the first index of I (the left gap is a−1). Each relevant nonempty constraint therefore has rank ≤g≤k−1. On an empty side the rank is zero, not k−1.

Choose λ_I in the left kernel of T[I,Later(I)] and ν_I in the right kernel of T[Earlier(I),I] with λ_Iν_I≠0. Such a pair exists: the two kernel dimensions sum to more than |I|, since an interior block has 2k−1 coordinates and two losses of at most k−1 each, and an endpoint has k coordinates and only one loss. Otherwise one kernel would lie in the annihilator of the other. Extend each vector by zero outside I.

These are exactly the existing published GroupedDisplacementRank.lean inputs, theorem card_le_displacement_rank_of_grouped_pairs: disjoint supports, each nonzero within-block pairing, λ_I kills the support of ν_J for I<J after acting on T, and Tν_J kills the support of λ_I. No assumption that the selected blocks cover every coordinate appears. In particular, the existing polynomial proof still uses the distinct values of all clocks, including on gaps, and its fiber evaluation handles repeated clocks unchanged. It gives rank(I+XT−TX)≥2k, contradicting rank≤2g+1≤2k−1.

Consequently, any compressed band of degree d with d+1≥4k²−2k+1 forces g≥k. This replaces the old degree 4k²−1 by d_k=4k²−2k. The compression already promises strict B. Equations (1) and the separated block geometry are the only changed matrix inputs.

## 3. Count the new layers without changing the published endpoint

For k≥3, the existing actual-cut extraction takes d_k≤j+1, 2d_k≤p and j+d_k≤p (and d_k≥1, automatic). For a paid layer the contributing grades are exactly

    d_k−1 ≤ j ≤ p−d_k.

There are p−2d_k+2 such grades. Since d_k≥30, their lower endpoint is at least 29 and their upper endpoint is at most p−30. Thus they are fully contained in both existing forward ranges j∈[5,p−8] and j∈[5,p−6]. At p=2d_k−1 the apparent one-grade overlap is NOT paid; the moment assumption forbids it. At p=2d_k exactly two grades contribute. Summing with the existing baseline two-jump invariant and either existing reverse branch proves the stated ordinary result. The field-to-ring reduction is the same maximal-ideal specialization. No new denominator beyond the original p! budget is introduced.

Exact first threshold: k=3 has d=30, p=60, grades 29 and 30. Next thresholds k=4,5,6 are p=112,180,264.

    p    old extra layers    new extra layers    old stage floor    new stage floor
   60           0                    2                  115              117
   70           2                   12                  137              147
  256         380                  422                  887              929

At p=256 the new summands are 198,146,78; the old ones were 188,132,60. For each already paid old k the gain is exactly 4k−2. If M=floor(sqrt((p+2)/8)) and p≥70, that part of the total gain is 2M²−8. At most the next index can be newly paid, because its new threshold is strictly higher than the previous index's old threshold; its possible contribution is O(M). Thus the gain is p/4+O(sqrt(p)) and the leading p^(3/2) coefficient is unchanged.

## 4. Geometry limits of this specific estimate

No gaps are placed at the ambient ends. The first and last blocks already exploit their empty constraints; omitting another end coordinate does not reduce an inter-block cut. With only the two cut rank budgets, an interior boundary with no skipped coordinate costs two possible rank losses g+1; a boundary with one gap costs two losses g plus one coordinate. The latter saves one overall. For the simple dimension criterion |I|>rank(left constraint)+rank(right constraint), summing block requirements charges one coordinate per block plus those two losses at each interior boundary. Thus within that calculation changing any gap to adjacency worsens the guaranteed width by one, and more unused coordinates cannot help. A one-sided extension of the support, without a shared coordinate for the within-block dot product, cannot guarantee an improvement: projecting the two null spaces to their shared coordinates still loses up to the same two ranks. This is a limitation of the coarse dimension proof, not an optimality claim for actual compressed bands or tableaux.

It would be false to replace the full upper-cut rank bound by rank G−1 for arbitrary strict B: with r=g+1 take T in two r-by-r blocks with T₁₂=I and all others zero, and B₂₁=I with all others zero. G=diag(I,0) has rank r, as does the full middle upper cut. Even an actual anchored band exhibits the distinction at g=0,d=1: use H=[[1,0],[1,1]], x=(0,1), B₂₁=1, W=0. Then T has both rows (−1,1), G has both rows (1,0), and the full first upper cut has rank 1.

## Weighted note

The changed matrix proof is weight-free. In the existing written beta-weight count (rk-erk-asymmetric-cut.md), with r≥12 and (m+r)!≠0, use the same new d_k with p replaced by r, and keep the previously proved 2r−6 base. Its extra sum is the same r+2−8k²+4k over the newly paid indices. This does not supply the ordinary reflected plus-one for arbitrary shifted m>0 or make any weighted claim native.
