# Native same-clock transport

The native module
[NearOrderClockReanchor.lean](../../lean/RKCert/ReviewedNative/NearOrderClockReanchor.lean)
uses the repository's reviewed FiniteRootedTree,
Φ (Butcher weight vector) and HasOrder (scalar
elementary weights). Its statements are over a coefficient
field and any finite linearly ordered set of physical stages.

The explicit re-anchor and its explicit inverse preserve
strict triangularity and each clock. All earlier incoming rows
remain literally unchanged. The genuine phi_edited theorem
transporting every Butcher weight vector through the cap uses
exactly the two rooted product cases: both factors match on the
old pair, or one has order at most two and consequently is
constant or the same clock on all three coordinates. The
phi_edited_of_ne and hasOrder_edited_iff theorems give
unchanged retained reads and equal scalar order. The exact
weight movement is editedWeights_at_anchor. The wider
written application to the fixed literal ERK12 chart is
separate; this module does not prove a stage floor.

Compiled as a separate public module and consumed by
[AuditNearOrderClockReanchor.lean](../../lean/AuditNearOrderClockReanchor.lean)
on repository-pinned Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All six audited statements depend only on propext,
Classical.choice, and Quot.sound. The source is
Mathlib-facing, not a stock Init arithmetic certificate.
