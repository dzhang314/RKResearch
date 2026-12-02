# Strict two-node prefix with matched repeated reads

Given the four checked low rows for a strictly causal operator in the
specified order on its original coordinates, this theorem excludes at
least three nonzero head labels in a strict prefix. It requires head zero
at clock zero and a specific cross-ratio identity at every potential
doubled second-clock repeat in that prefix. The identity is tested on the
original physical receiver and the first measured opening at its clock.
No individual tap vanishing, shifted adjoint row, pooling hypothesis, or
independent reversed order is assumed. This is a generic chronology
lemma, not an ERK stage-count bound.

## Replay

Build the pinned dependencies in their own recorded source order, then the
source and fresh audit in this packet's `SOURCE_ORDER.tsv` using Lean 4.36.0
and the repository-pinned Mathlib. The two last rows are separate Lean
invocations, with the first invocation's object on the second's search path.
Both checked successfully, and each audited endpoint reports only
`propext`, `Classical.choice`, and `Quot.sound`:

- `RKResearch.Certified.Graded.Reverse.TwoNode.two_node_confinement_on_prefix_of_matched_repeats`
