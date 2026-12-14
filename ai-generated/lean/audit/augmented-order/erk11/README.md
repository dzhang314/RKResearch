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

From a checkout containing this directory, run the generator in a
fresh working directory. It reads the archived tableau, witnesses,
and basis code from a digest-checked Git revision.

~~~sh
repo=$(git rev-parse --show-toplevel)
packet="$repo/ai-generated/lean/audit/augmented-order/erk11"
work=$(mktemp -d)
cp "$packet"/*.py "$packet"/reproduce.sh "$work/"
cd "$work"
sh reproduce.sh "$repo"
sha256sum -c "$packet"/GENERATED-SHA256SUMS
~~~

The fourteen generated Lean modules total 178,835 bytes. They are
not checked in: the generator reproduces the exact sources, and
the [receipt](REPLAY.json) records both runs. Use a temporary Lean
checkout or an overlay for the generated modules. Their import
root is `core`; the endpoint sources are `Audit11.lean` and
`Audit11Witness.lean` in this packet. The two endpoints were checked
on Lean/Mathlib 4.34.1 and 4.36.0, with matching output and no
admitted proofs. No 4.37 RC or whole-package claim is made.
