# Exact order fifteen for the 38-stage explicit tableau

The [38-stage tableau](../../../../research/erk-signed-reverse/order-15-factorial-38/tableau-15-factorial-38.json)
has exact order 15 over every nonzero commutative unital ring in
which \\(15!\\) is invertible. This Lean certificate verifies the
existing factorial-unit upper bound. It does not lower the real
upper bound or verify the separate paired construction in 37 stages.

The shared certificate checks 3,759 graft pairs on 257 basis
vectors instead of enumerating 141,083 rooted conditions. Both
[next-order witnesses](../../../../research/erk-signed-reverse/order-15-factorial-38/witness-15-factorial-38.json)
are checked in Lean. Their cleared defects have an integer linear
combination equal to \\(D^{16}\\), where the common coefficient
denominator \\(D=60958770120260812800000\\) divides \\((15!)^3\\).
Thus the failures cannot both disappear after a permitted change of
coefficients.

Use the [shared generator](../README.md#generate-and-check-the-packets)
with argument 15. It regenerates [110 modules](GENERATED-SHA256SUMS).
The largest integer reductions are split across Lean modules; the
shared proof checks the partitions cover every case. The older
certificates still regenerate byte for byte.

On Linux, from the Lean subpackage of your checkout, after generating
the new sources in the temporary directory described in the shared
recipe:

~~~sh
audit="$repo/ai-generated/lean/audit/augmented-order"
lake build +RKCert.ReviewedNative.AugmentedPacketPivots
lake env python3 -IB "$audit/packet/replay.py" \
  "$work/15/core" "$audit/erk15/Audit15.lean" "$work/replayed-15" \
  --setup-base .lake/build/ir/RKCert/ReviewedNative/AugmentedPacketPivots.setup.json \
  --first CheckClosure9_1 --first CheckClosure15_4 --first CheckBranch22
~~~

The generated directory and output directory are separate. The
option above reuses the matching Lake import paths to avoid loading
unneeded private artifacts. See the [per-module receipt](REPLAY.json)
and [typed endpoint](Audit15.log). Both Lean/Mathlib 4.34.1 and 4.36.0
checked the same sources with warnings treated as errors. The receipt
marks the unchanged modules carried over from the earlier checked
batches; the split coverage proofs and final audit were checked afresh.
A separate, fresh [Lean 4.37.0-rc2 replay](REPLAY-4.37.0-rc2.json)
checked all 111 steps against the matching Mathlib tag. Every generated
source hash and output hash, including the typed endpoint, matched the
record above. This checks the order-15 packet, not the whole package.
