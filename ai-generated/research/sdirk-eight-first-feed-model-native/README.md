# A true first-clock cubic from one physical feed

Consider any lower-triangular order-eight tableau over a characteristic-zero field, of width at most ten and common nonzero diagonal γ. Use the true active forward heights (ancestors of original nonzero weights). Suppose there is no eight-edge path ending at a live output, and heights 0, 1 and 2 are singletons. The native theorem `CubicReads.first_feed_model` gives an integral cubic relation in γ and the original clock x at height 1.

Put N = A − γI, h = c − γ1 = N1, t = x − γ, and s = Nᵢⱼ for the tap from the height-one stage j to the height-two stage i. Define

    L = 8! bᵀ N⁷ 1,        W = 8! bᵀ N⁵ (C − xI) N1,
    B = γ² + 2γt − t²,     F = 4tγ² − B(2γ − t).

The conclusion is **γ²(3t−2γ)W − FL = 0**. The height-one clock x is not an interpolation parameter. In the final theorem the literal words L and W are expressed using their exactly paid integral word models, so the result is a polynomial condition on γ and x alone. This packet contains no projection onto γ and no exclusion of a diagonal.

Two original equations eliminate s:

1. For d = 2Ac − c² the universal cubic identity gives γ²h ⊙ d = pNd. At j, the only strict predecessor is the unique source, and t ≠ 0; its coordinate forces p = dⱼ = B. At i, the [second-height theorem](../sdirk-eight-earliest-double-not-two-native/) gives hᵢ = 2t. Substitution into the same physical identity gives sF = 2γ²t(3t − 2γ). No other coefficient or weight is divided out.
2. Both N²1 and (C−xI)N1 vanish below height two. The row bᵀN⁵ vanishes above height two. Their pairings therefore use only the stage i, and the literal coordinates there are st and 2t². This gives sW = 2tL. Combining the two relations cancels only 2t, known nonzero. Neither W nor F nor B nor L is inverted.

The argument retains interior silent weights, source-skipping contributions and cancellations in weighted path totals. The generic physical lemmas `first_feed_moment` and `first_feed_residual` are exposed separately from their order-eight application.

## Replay

From this canonical packet directory, with a pinned project-free Lean 4.36.0 Mathlib/package path:

    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c SHA256SUMS
    python3 -B direct.py | diff -u direct-exact.txt -
    python3 -B replay.py plan | diff -u closure.txt -
    python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -

The independent literal control constructs nine-stage matrices before imposing any order assumptions. It checks the raw row residual, both moment reads, and the exact elimination identity even for zero or cancelling reads. Its finite-field sweep is a check on scalar boundary algebra, not a transfer from a good prime.
