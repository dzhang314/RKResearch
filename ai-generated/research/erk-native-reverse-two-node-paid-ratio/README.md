# Two-node repeat with an actual paid ratio

Over a characteristic-zero field, at a repeated second clock, the first two
scalar low rows force the total second-clock incoming tap to vanish if the
actual head and companion reads agree with the calibrated ratio. The second
theorem combines this with the established undoubled case, preserving the
four-row two-clock propagation without requiring the repeated head and
companion reads to vanish individually. No fifth or shifted adjoint row is
assumed. The conclusion concerns an aggregate tap, not each physical tap.

## Replay

Build the pinned dependencies in their own recorded source order, then the
source and fresh audit in this packet's `SOURCE_ORDER.tsv` using Lean 4.36.0
and the repository-pinned Mathlib. The two last rows are separate Lean
invocations, with the first invocation's object on the second's search path.
Both checked successfully, and each audited endpoint reports only
`propext`, `Classical.choice`, and `Quot.sound`:

- `RKCert.ReverseTwoNode.two_node_repeat_of_paid_companion_ratio`
- `RKCert.ReverseTwoNode.two_node_step_of_paid_repeat_ratio`
