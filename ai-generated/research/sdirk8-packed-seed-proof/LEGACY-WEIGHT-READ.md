# The legacy rational constructor reads the same weight factors

The [weight-numerator readout](WEIGHT-NUMERATOR.md) concerns the
integer packet. This proof identifies it with the factor computed
by the original rational-list constructor, before division by the
nodal derivative. The theorem
[LegacyRead.eval_legacy_L_eq_weightNum_fraction](src/AuditSDIRK8LegacyL.lean)
holds for the five representative reflected stages at a selector
root in any characteristic-zero field.

Both constructors observe the same affine coefficient-list update.
Scaling the clock by \(D\) scales the coefficient at position \(j\)
by \(D^{9-j}\). The existing indexed-fold and power-table observers
then account for the common \(2520D^9\) scale in the moment. The
proof reads the actual legacy slots; it neither assumes the
coefficient relation nor re-evaluates a stored residue numerically.

The constructor's list and rational definitions are in
[ConstructCore](src/RKCert/ReviewedNative/SDIRK8ACWordWitnessConstructCore.lean).
The [matrix facade](src/RKCert/ReviewedNative/SDIRK8ACWordWitnessConstruct.lean)
keeps the original declaration names and imports matrix support only
for downstream consumers. The core and the equality both compiled
and passed independent kernel replay on Lean 4.34.1 and 4.36.0.
The matrix facade separately compiled on both pins; the inspected old
and new declaration types and axiom reports match byte-for-byte. See
the [receipt](LEGACY-WEIGHT-READ-REPLAY.json) for exact sources.

## Replay

Prepare the generated seeds and build the
[nodal-moment certificate](NODAL-MOMENTS.md) on the chosen pin. The
equality needs neither the matrix facade nor the grouped product
certificate. Use the existing replay function:

~~~sh
replay_modules RKCert/ReviewedNative/SDIRK8ACWordWitnessConstructCore \
  AuditSDIRK8LegacyL
~~~

This pays the representation equality for \(L_i\), not nonvanishing,
the complete reciprocal, the selected real root, or full tableau
order. None of the generated coefficient files are tracked.
