# Exact order eleven for the archived 23-stage explicit tableau

This is a test of the shared Lean certificate at a larger order,
not an upper-bound improvement. The separate [22-stage method](../../../../research/erk11-twenty-two-shared-origin/LEAN.md)
already has an end-to-end Lean certificate.

The [archived tableau](../../../../research/erk-signed-reverse/tableau-11-weighted.json)
has exact order eleven over every nonzero commutative unital ring
inverting \(11!\). The order proof checks 640 graft pairs with
integer packets, and the failure of order twelve uses two trees
with a common bank of 22 subtree columns. Their scaled defects have
an integer combination \(D^{12}\), which cannot vanish if \(D\)
is a unit. The common coefficient denominator is
\(D=5867769600000\), a divisor of \((11!)^4\).

In the order proof, integer cross-multiplication checks the
coefficients found by rational elimination. The
[pivot lemma](../../../RKCert/ReviewedNative/AugmentedPacketPivots.lean)
recovers the equations at already checked pivot coordinates.
No pivot multiplier is inverted in the target ring.

## Reproduce

Use the [shared generation and Lean overlay recipe](../README.md#generate-and-check-both-packets).
The compatibility command `sh "$audit/erk11/reproduce.sh" "$repo"`
selects order 11 in a fresh working directory. The [manifest](GENERATED-SHA256SUMS)
and [replay receipt](REPLAY.json) are unchanged: 14 modules, 178,835
bytes, with separate [order](Audit11.lean) and [exclusion](Audit11Witness.lean)
endpoints checked on Lean/Mathlib 4.34.1 and 4.36.0. The archived
comment at `exists_23` says `13!`; its [theorem type](Audit11.log)
requires only `11!`. Preserving the comment preserves the source hash.

To replay the original standalone scripts rather than the shared
generator, extract the original packet from its exact Git revision:

~~~sh
set -eu
repo=$(git rev-parse --show-toplevel)
old=c4245e9841186c54aed10e68e514823c32e4b6b7
packet=ai-generated/lean/audit/augmented-order/erk11
work=$(mktemp -d)
git -C "$repo" archive "$old" "$packet" | tar -xf - -C "$work"
cd "$work/$packet"
sh reproduce.sh "$repo"
sha256sum -c GENERATED-SHA256SUMS
~~~
