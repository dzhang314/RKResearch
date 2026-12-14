# One reflected nodal-moment identity for all ten SDIRK8 stages

At a root of the selector polynomial, the integer list used for
\(\operatorname{momentNum}\) represents the degree-nine polynomial
obtained by omitting one of the ten clocks. The clocks occur in five
reflected pairs. Omitting either member of a pair leaves the same four
squared roots and changes only the sign of the remaining centered
linear factor. A single identity therefore reads all ten moments.

The checked entry point is
[IntegerGuard.eval_momentNum_reflected](src/AuditSDIRK8NodalMoments.lean).
It holds over any commutative ring at a selector root and retains the
factor \(2^9\); it does not assume that \(2\) can be cancelled. The
concrete module observes the same finite fold that computes the
integer numerator, rather than supplying separate coefficient or degree
assumptions. It uses reusable indexed-fold and finite polynomial moment
lemmas. The only finite enumeration in the reflection proof checks
permutations of ten labels, not selector values or tableau arithmetic.

All five source modules compiled and replayed in the kernel on Lean
4.34.1 and 4.36.0, using the matching Mathlib revisions listed in the
[receipt](NODAL-MOMENTS-REPLAY.json). The centered readout does not
establish the selected real root, a nonzero denominator, a reciprocal,
row sums, or word order.

## Replay

Use the [existing setup](README.md#reproducing-the-inputs) to generate
the seed data and set up a separate dependency tree for each pin.
Build or reuse the nine IntegerGuard providers recorded in
[NODAL-MOMENTS-REPLAY.json](NODAL-MOMENTS-REPLAY.json), in particular
the exact generated data. The orbital and packed A/M audits are not
prerequisites. Run the existing replay_modules shell
function from the packet setup with these arguments:

~~~sh
replay_modules \
  RKCert/ReviewedNative/CenteredMomentsDegreeNine \
  RKCert/ReviewedNative/CenteredAffineEvenMoments \
  RKCert/ReviewedNative/CenteredMonomialMoments \
  RKCert/ReviewedNative/ObservedIndexedFold \
  AuditSDIRK8NodalMoments
~~~

The five source hashes in the receipt are relative to this packet.
No generated data or build artifacts are tracked.
