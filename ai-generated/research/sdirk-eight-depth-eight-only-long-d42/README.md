# All remaining true depth-eight placements require the single long D42 curve

For a characteristic-zero ordinary order-≥8 lower triangular RK tableau with common nonzero diagonal γ, at most ten physical stages and exact active depth eight, let v be its first normalized shift on the long singleton cover. **Then D42(γ,v)=0**, where D42 is the irreducible bidegree-(42,18) factor of the [long projection](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md). This is the same long factor for all remaining true forward double heights 1,6,7. In particular D48 has no physical point outside D42; an intersection of D42 and D48 remains a *D42 candidate*, not a point excluded here. The proof does not show that D42 is empty, does not cover depth nine and does not change the real strict interval 10–11. This D42 is not the different ordered central-clock polynomial of the same bidegree.

The [central closure](../sdirk-eight-depth-eight-central-double-impossible/README.md), [other true height restrictions](../sdirk-eight-depth-eight-double-three-five-impossible/README.md) and [true reverse height transfer for 6/7](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md#which-original-graph-placements-this-covers) give the stated layouts. Orient from the true double at short height 1, and give the long side its fixed complementary labels. No assumption that all complementary labels are true reverse heights is needed. Write a,c,d for the long singleton clocks at labels 3,5,6. The short clocks at 2 and 3 and the true head law give 2c=3d+γ−1. In a signed orientation the starting column is the original b, never an independently normalized tableau.

Use the long grade-two H and strict operator M, and short C,N=Mᵀ,z_s. As in the [rank-control proof](../sdirk-eight-depth-eight-long-three-site-rank/README.md), pair long columns and short rows with normalization 8!. Define nⱼ=Nʲz_s; put L=⟨MH,n₄⟩,
```
U=(C−(1−d)I)n₂,    W=L U−⟨M²H,U⟩ n₃.
```
L is [genuinely nonzero](../sdirk-eight-depth-eight-double-first-live-long-norm/README.md). The [singleton calibration](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md#a-grade-three-double-side-input-delayed-to-height-four) therefore puts W at short heights ≥4; this remains a grade-three physical vector, possibly zero. With long Y and the true a, (Y−aI)H and MH start at long label ≥4, whereas both W and n₄ end at long label ≤4. Hence the actual singleton 4 gives
```
Q(a,d)=L⟨(Y−aI)H,W⟩−⟨(Y−aI)H,n₄⟩⟨MH,W⟩=0.
```
The greatest cost of an individual scalar read is 3+4=7. Separately the three genuine long marks give E(a,c,d)=a|cd=0, from the five slots on H and the singleton cut between its early and later marks.

Write the genuine long bilinear as a|c=a₀+a₁a+a₂c+a₃ac=0. In both E and Q substitute the **homogeneous** pair
```
(a_n,a_h)=(−2a₀−(3d+γ−1)a₂, 2a₁+(3d+γ−1)a₃)
```
for (a,1), and (3d+γ−1,2) for (c,1). Even a zero pair remains proportional to the true clock, so the two substituted polynomials vanish with no division by an original mark slope. The two original integer identities, for ℓ the primitive long norm (L a nonzero numerical multiple of ℓ), are
```
H₀=γ²v³(v−1)²(v−2)ℓ,
E_raw=−43008 H₀·e,           Q_raw=86016 H₀·q.
```
The strict diagonal, live first edge, [separate vertical exclusions](../sdirk-eight-depth-eight-long-vertical-ends-impossible/README.md) and live norm pay every scalar removed. The primitive e and q have exact (γ,v,d)-degrees (12,3,3) and (18,6,2), with 172 and 348 terms. Their full original integer Sylvester determinant has the identity
```
Res_d(e,q)=896 γ⁸ D9(γ,v)² D42(γ,v).
```
The true d is finite, so the padded cubic/quadratic determinant vanishes even if one or both specialized leading coefficients vanish. Its actual bidegree is (68,24). The [separate unconditional D9 exclusion](../sdirk-eight-depth-eight-long-d9-impossible/README.md) and γ≠0 give the conclusion. No D48 factor was divided out, no ideal was saturated at an intersection of the two large curves, and no property of unexamined nonreal roots is used.

With python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu direct.py` and `python3 -Bu kernel.py`. The direct reconstruction uses literal chronological/adjoint rooted words for both raw integer equations. It separately expands the five-by-five Sylvester determinant at 25 entire integer-v sections with γ still an indeterminate. They cover the actual v-degree bound 2·3+3·6=24. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightOnlyLongD42.lean) independently checks the exact signed integer convolution of the original factors: seven v-sections for D9² and all 25 for 896γ⁸D9²D42. Coefficients in γ are packed at base 2¹⁹⁸; the sum of absolute coefficient products plus the target norm bounds each nonnegative side strictly below that base in every slot. This is a lossless full factorization check, not a residue or fingerprint. Use `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` to build and separately import it. The graph transport and Sylvester derivation are source proofs, not an end-to-end native HasOrder theorem.
