# Unconditional original integral clock cofactor zero

The original full nine-edge-frame cofactor identity is independent of
every ratio guard, ordinary defect assumption, and individual
cofactor nonvanishing. This packet separates that zero from the old
general guarded conjunction without changing its hypotheses.

Over a characteristic-zero field, let F be the actual nine-edge frame
of an ordinary order-eight lower-triangular RK tableau with common
nonzero diagonal g. Then the original integral cofactor

    integralCofactor g (F.t/g) (F.u/g)

is zero. This is the former first conjunct of the old original_integral
theorem. It uses the three physical paid rows, the already checked
integer cell tables, and the homogeneous scaling identities; it
does not use the heavy general vertical-end exclusion, a quotient by
a cofactor, or a division by the ratio guard.

The endpoint is
**RKResearch.Certified.Graded.DepthNine.RegularClock.original_integral_zero**.
No clean-opening assumption is needed. This is not yet equality with
the symmetric tensor, a valuation statement, or a stage-count theorem.

The pure IntegralClockCore is the exact moved definitions and identities
from the older RegularIntegralClockCofactor source. The compatibility
diff is an isolated proposal only: an eventual public wrapper would
retain the old original_integral statement and heavy public import,
calling this new zero for its first conjunct. No old wrapper is
rewritten or freshly built in this packet. The parent physical guard
packet remains standalone until a wider import-dependency review.

Both newly compiled proof modules passed with zero diagnostics in
7.323 and 1.507 seconds. The 8.174-second focused audit confirms
reflected_mul, shifted_mul, and scaled_gates use only propext and
Quot.sound; original_integral_zero additionally uses Classical.choice.
The largest new peak RSS was 1,604,352 KiB.

The replay re-derives the 1,513 historical source closure from the
immutable Git parent and verifies the exact aggregate of all 7,570
ancestor artifact files, including five from the already checked
physical-core parent. It reuses that parent's pinned replay helpers.
No large historical source/object table is copied. The 47 stock
families and all 15 new artifact hashes are checked, along with the
exact four-name standard-only audit. All historical locks stay pinned
to their original revisions.

    python3 -B replay.py --repo REPO --lean LEAN --library-root REPO/.lake/packages --physical-seal PHYSICAL_PACKET --ancestor LEGACY_OVERLAY --ancestor PHYSICAL_OUTPUT --verify-only

For a fresh independent check replace --verify-only by --output NEW_DIRECTORY.
The pinned historical replay engine applies the serial 30-second/3-GiB
per-module caps.
