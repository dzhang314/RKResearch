# Exact native order-eleven clock delay and all three reverse charts

Scope: a genuine reviewed `HasOrder 11` strictly lower triangular sixteen-stage tableau over a characteristic-zero field. This builds on the already frozen penultimate and prefix-decoder packets.

The first four clock advances each add exactly one dimension and give the *whole* respective marked rooted grades. In zero-based advance `j`, the actual marked ranks are `11 + terminalDebit + j` for `j=0,1,2,3,4`. The mark is the literal final coordinate and is present only when the first native reverse seed vanishes. All support and chronology use those original coordinates.

`native_no_short_invariant_closure` supplies the missing early-stall contradiction. A reflected-clock component in an invariant subspace is an actual native vector by Lagrange interpolation. If its nonendpoint output is nonzero, its remaining top unary tap is nonzero, so strict chronology forces a physical site before the cutoff. This bounds the number of distinct charged values by `δ+1-j` for the `j`th actual cyclic iterate in a putative invariant band of delay `δ≤3`. At `j=δ`, the fourth-tap vanishing kills the sole possible charge. At each earlier `j`, consecutive vanishing positive powers kill all its charges by a finite Vandermonde test. Hence all five original positive taps would vanish on the late space, contradicting the actual ten-row decoder obstruction.

The reverse chart uses the equivalent primal recurrence: at a noninvariant one-dimensional increment, the preceding space is the intersection of the next space and its reflected-clock preimage. This gives the exact moment conditions with either one detector or a single clock-localized row plus a detector. `native_clock_chart` obtains all three possibilities: a marked rank-one endpoint chart with the quadratic seed, an unmarked rank-one chart with the first reverse seed, or an unmarked terminal hyperplane with the first seed as its localized row and a second detector vanishing in the literal last slot. The last reflected clock in an unmarked chart is proved nonzero using the saturated actual reverse flag and the endpoint coordinate exclusion. No detector-tail injectivity or final exclusion is stipulated.

This packet does not claim the unrestricted stage-17 floor in Lean; tail filling, the causal Newton shift contradictions, and weighted short-prefix obstruction are separate. All mathematical terms follow `ai-generated/lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md`, its odd-order predecessor, and the linked clock-localized tail notes.

## Replay

Build the six listed reviewed modules in manifest order on the pinned reviewed Lean/Mathlib after the earlier two packets. Replay `Audit.lean`; only the three usual kernel axioms occur. Verify paths from `ai-generated/lean` via `sha256sum -c evidence/erk11-native-clock-delay/SHA256SUMS`.
