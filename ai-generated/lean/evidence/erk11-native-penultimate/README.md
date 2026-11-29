# The full native penultimate bridge for the ERK11 floor

`native_fin16_penultimate_zero` proves that for every strictly explicit sixteen-row reviewed order-eleven tableau, the actual fourth unary tap vanishes on every normalized rooted column through tree size six whose first ten coordinates vanish. This is a statement on literal physical vectors, not on a polynomial surrogate. It also holds on adding any multiple of the actual final coordinate, by strict triangularity. The coefficient domain is a characteristic-zero field.

This extends the earlier `erk11-native-floor-bridges` packet, whose no-top path proof and early-decoder theorem it imports. No source in that earlier freeze has changed. The moment cutoff is proved here in both branches rather than assumed:

1. The missing top read is the existing literal six-row path proof. Every surviving four-edge path omits the endpoint of an actual missing edge (or the leading row is already zero); the middle three-edge exception would traverse precisely that missing edge.
2. A nonzero top read injects into each one-row causal quotient of the actual terminal path. Starting from the literal leading coordinate of the commutator, vanishing of the next three output reads promotes its difference from the truncated reciprocal vector by three further rows. No full suffix basis, clock distinctness, or division by a clock gap or penultimate tap is imposed.
3. One diagonal factor on the last possible coordinate sees only the clock. Two factors at the penultimate coordinate satisfy the exact polynomial `(Y-u)(Y-w)` modulo the next two slots. This derives all three `R=3` equations from paid rooted order; the endpoint guard follows from the literal equality of two adjacent diagonal restrictions, not from a generic distinct-eigenvalue condition.
4. Compare with the actual next rooted late vectors `A v` and `(Y-y₀)v`. At budget four the wedge holds on the entire late space, including its top kernel and the equal-clock branch. The two actual evaluations then force the original penultimate tap to be zero.

Together with the ten-row decoder obstruction in the first packet, these formalize the two new bridges specific to effective order eleven in `ai-generated/lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md`. The full unrestricted seventeen-stage theorem is **not** yet asserted in Lean here: the maximal clock-delay and detector/Newton short-prefix exhaustion remain separate.

## Replay

Build the five listed `RKCert.ReviewedNative` modules in manifest order in the pinned reviewed Lean/Mathlib environment after the preceding bridge packet. Then check `Audit.lean`. The recorded kernel output has only standard axioms. Verify paths from `ai-generated/lean` with `sha256sum -c evidence/erk11-native-penultimate/SHA256SUMS`.
