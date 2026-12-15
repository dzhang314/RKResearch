# Exact order seventeen for the 50-stage explicit tableau

The [uniform 50-stage construction](../../../../research/erk-signed-reverse/FACTORIAL-ORDERS-17-18.md)
has exact order 17 over every nonzero commutative unital ring in which
\(17!\) is a unit. The [typed endpoint](Audit17.log) certifies that
existing upper bound, not the paired 49-stage constructions or a
stage minimum.

The [shared generator](../packet/generate.py) reconstructs the literal
from seven SHA-256-pinned constructor files and the grade-nine seed at
commit `bcd8fc0d5f518415ccec11e7f5e0e7feaa4a5a4a`. It uses
`projected_middle.py 17` with no grid override and verifies the resulting
JSON SHA-256
`05128e5d98bb97a8e281ce62e0c4ca6eb433cc63bf42f5d43712a60ac46e2bbd`.

The 388 generators require 8,045 ordered graft checks. The denominator
\(D=771571778531264815104000000000\) divides \((17!)^3\).
The packet checks an integer Bézout identity for two order-18 defects:
the full bush and the tree with six leaves and a bush of order 11
attached to its root. Their balances cannot both vanish after any
nonzero base change that makes \(D\) a unit. The
[integer packet theorem](../../../RKCert/ReviewedNative/AugmentedIntegerPacket.lean)
cancels elimination scales before base change, without assuming those
scales are units.

## Replay

Follow the [shared generation instructions](../README.md#generate-and-check-the-packets)
with argument 17. The [manifest](GENERATED-SHA256SUMS) covers all 279
generated modules. Source generation and integer checks are not a Lean
replay.

From the matching prepared Lean subpackage, with the shared recipe's
`repo` and `work` variables, use a fresh run directory for each pin.
Run the pins separately and leave their base dependencies unchanged.

~~~sh
audit="$repo/ai-generated/lean/audit/augmented-order"
LEAN_NUM_THREADS=1 lake env python3 -IB "$audit/packet/replay.py" \
  "$work/17/core" "$audit/erk17/Audit17.lean" "$work/replayed-17" \
  --setup-base .lake/build/ir/RKCert/ReviewedNative/AugmentedPacketPivots.setup.json \
  --first CheckMetaDiag17 --first CheckMeta6 --first CheckClosure17_1 \
  --first CheckClosure17_10 --first Witness --first CoverBranch17
~~~

Lean/Mathlib 4.34.1 and 4.36.0 completed all 280 checks,
reusing 83 and 97 previously validated modules, respectively. The
[compact receipt](REPLAY.json) records the pins, source and output
hashes, validated reuse and per-module resources. Both runs freshly
checked `Audit17` and reported only standard axioms, with byte-identical
output. This is a targeted replay, not a whole-package or 4.37 RC check.
