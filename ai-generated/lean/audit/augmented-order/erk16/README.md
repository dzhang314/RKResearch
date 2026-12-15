# Exact order sixteen for the 44-stage explicit tableau

The [uniform 44-stage construction](../../../../research/erk-signed-reverse/FACTORIAL-ORDER-16.md)
has exact order 16 over every nonzero commutative unital ring in which
\(16!\) is a unit. This certificate targets that existing upper bound,
not the pair of 43-stage tableaux for narrower coefficient domains or
the smaller real upper bound.

Unlike [order fifteen](../erk15/README.md), the archived input is a
constructor, not a checked-in tableau. The [shared generator](../packet/generate.py)
extracts seven SHA-256-pinned source files from commit
`bcd8fc0d5f518415ccec11e7f5e0e7feaa4a5a4a` into a temporary directory.
It runs [projected_middle.py](../../../../research/erk-signed-reverse/projected_middle.py)
at order 16 without a grid override, checks the resulting JSON against
`UNIFORM[16]` in the [pinned receipt](../../../../research/erk-signed-reverse/verify_projected_pair.py),
and takes the tall and bushy witnesses from `DEFECTS_17[0]`.
The literal SHA-256 is
`6cb0110e407c80b997c8d4319fb637980cd1f9b45e55fe1860d175838fa65958`.

The 322 generators require 5,689 ordered grafts instead of 376,464 tree
checks. The coefficient denominator \(D=1048429887298365719347200000000\)
divides \((16!)^4\). If \(U,V\) are the integer balances at the tall and
bushy trees of order 17, respectively, then

\[
1093109022720000\,(80731927702\,U - 3991249969682656467268845887243\,V)
= D^{17}.
\]

Thus the two defects cannot both vanish in any permitted coefficient
ring. The elimination scales need not be units in that ring: the
[packet theorem](../../../RKCert/ReviewedNative/AugmentedIntegerPacket.lean)
cancels them over the integers before changing coefficients.

## Replay

Follow the [shared generation instructions](../README.md#generate-and-check-the-packets)
with argument 16. Check the [199 generated modules](GENERATED-SHA256SUMS)
before invoking Lean. Construction, integer checks and manifest
verification alone do not certify the Lean endpoint.

On Linux, from the matching Lean subpackage with the shared recipe's
`repo` and `work` variables:

~~~sh
audit="$repo/ai-generated/lean/audit/augmented-order"
lake build +RKCert.ReviewedNative.AugmentedPacketPivots
lake env python3 -IB "$audit/packet/replay.py" \
  "$work/16/core" "$audit/erk16/Audit16.lean" "$work/replayed-16" \
  --setup-base .lake/build/ir/RKCert/ReviewedNative/AugmentedPacketPivots.setup.json \
  --first DataRows2 --first Branches7 --first Witness --first CheckBranch8 \
  --first CheckClosure14_4 --first CheckClosure9_1 --first CheckClosure16_6 \
  --first CoverBranch16
~~~

The early checks exercise the widest integers (grade 9), four batches
of shared witness subtrees, the largest closure batch (5 + 9), the
8 + 8 grafts, and the 22 ranges covering the last branch grade.

Both Lean/Mathlib 4.34.1 and 4.36.0 completed all 200 steps.
The 4.34.1 run checked all steps afresh. The 4.36.0 run resumed
under the unchanged dependency snapshot, validating and reusing 148
completed steps before checking the remaining steps afresh.
The [replay receipt](REPLAY.json) records the two pins and per-module
resources. All checked source and output hashes agreed, and the
[typed endpoint](Audit16.log) reports only standard axioms.
This is a targeted replay, not a whole-package or 4.37 RC check.
