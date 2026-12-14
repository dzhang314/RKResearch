# Verified primitive F product at the selector root

The Lean product joins the five **normalized** moment values and the two raw
integer scalar factors. It uses five short packed products and the existing
scaled grid, whose final remainder is the same `f0` used by the E attachment.
The separate normalization proves the exact integer scale identity after
removing and then restoring a common factor of `d^61`, where `d = D/13`.
The product and leaf readouts require only a commutative ring and a root of
the selector polynomial. No stage factor is divided out.

This is a verified arithmetic join, **not** a proof of the constructor’s
reciprocal or full tableau order. In particular the semantic identification
of all five normalized Q values with the actual centered moment operands
remains separate. See [CENTERED-MOMENTS.md](CENTERED-MOMENTS.md) for the
already checked arithmetic of those values.

Both Lean 4.34.1 and 4.36.0 passed strict compilation and independent
kernel replay of all fifteen units in this package. The
[original Lean receipt at the proof revision](https://github.com/dzhang314/RKResearch/blob/4adac64b051f751bf5d8fe1697fb14e39afb4271/ai-generated/research/sdirk8-packed-seed-proof/PRIMITIVE-F-TREE-REPLAY.json)
records the original [exporter](https://github.com/dzhang314/RKResearch/blob/4adac64b051f751bf5d8fe1697fb14e39afb4271/ai-generated/research/sdirk8-packed-seed-proof/export-primitive-f-tree.py),
generated sources, logs and output hashes. The current exporter reuses
the authenticated centered arithmetic. Its
[source-equivalence receipt](PRIMITIVE-F-TREE-EXPORT-EQUIVALENCE.json)
pins the new driver and records that all eleven generated Lean sources
are byte-identical. This comparison is a source replay, not a new Lean
build. The generated coefficient tables and gates remain untracked.

## Reproducible build order

Use the already generated selector, primitive C and terminal data inputs
from the centered-moment replay. Generate the data module with
`python -B export-primitive-f-tree.py DATA C_DATA T_DATA PACKET --f-tree-lean`
as `RKCert/ReviewedNative/SDIRK8PrimitiveFData.lean`. With the same input
arguments, use `--f-band i` and `--f-grid i` for each `i = 0, …, 4`
to emit the modules `PrimitiveFBand{i}` and `PrimitiveFGrid{i}`.
Load the centered-moment and E-attachment providers on the same Lean pin.
Compile the new data module, then `AuditSDIRK8PrimitiveFMultiplication`,
`AuditSDIRK8PrimitiveFLeaves`, `AuditSDIRK8PrimitiveFNormalization`,
the five bands and five grids, and finally `PrimitiveFComplete`.

## Semantic continuation

`AuditSDIRK8CenteredMomentSemantic` identifies all five normalized Q
values with the actual omitted-clock quartic moments. One polynomial
identity handles all five omissions. The proof restores the scale by
multiplication, and holds over any commutative ring at a selector root.

The separate `AuditSDIRK8LegacyLFromHeadQ` client converts those five
identities into cleared equalities with the actual old L factors over
a characteristic-zero field. It does not divide by the individual clock
centers. Both sources passed strict compilation and independent kernel
replay on Lean 4.34.1 and 4.36.0. See the
[exact receipt](CENTERED-SEMANTIC-REPLAY.json). The aggregate legacy
inverse identity and its use in the constructor are still separate.

## The evaluated constructor inverse and reciprocal lookup

`AuditSDIRK8LegacyInverse` joins the centered-moment, primitive F,
attachment, terminal and scale identities. At any selector root over a
characteristic-zero field, the actual legacy guard product times the
stored inverse evaluates to one. The aggregate cancellation uses only
the fixed nonzero scale, not any individual stage factor.

`AuditSDIRK8GroupFactorsValues` proves the running-product invariant for
the actual `groupFactors` routine. `AuditSDIRK8LegacyReciprocals` applies
it to the constructor's factor list and indexed lookup. No proof uses
the historical Boolean guard as an assumption or asserts its value.
The selected real root, constructed tableau rows, and full order
conditions remain separate.

These three sources passed strict compilation and independent kernel
replay on Lean 4.34.1 and 4.36.0; see the
[reciprocal replay receipt](LEGACY-RECIPROCALS-REPLAY.json).
