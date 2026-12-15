# Exact augmented order certificates in Lean

The [shared theorem](../../RKCert/ReviewedNative/AugmentedOrderCertificate.lean)
proves the graded recurrence used by the exact Python verifier.
A certificate can show closure on generator pairs instead of
enumerating trees. Over a commutative coefficient ring, the exact
span maps into the kernel of the balance functional if and only
if the associated order conditions hold. The target map may have
a kernel, provided the cleared denominator becomes a unit.

The fixture uses the same integer data for two different coefficient
rings. It proves order at least three over \(\mathbb Z/25\mathbb Z\)
by closed bands and disproves order at least three over
\(\mathbb Z/125\mathbb Z\) by a grade-three tree that fails the
balance test. This is a test of coefficient transfer, not a claim
about the minimum stage count in either ring.

Both audits passed on Lean/Mathlib 4.34.1 and 4.36.0 with warnings
treated as errors. Their output agrees byte-for-byte; the
[receipt](REPLAY.json) records the checked source and output hashes.
There was no full-package or 4.37 RC build in this replay.

From `ai-generated/lean` with the corresponding pinned dependencies:

~~~sh
lake build RKCert.ReviewedNative.AugmentedOrderCertificate
lake env lean -DwarningAsError=true audit/augmented-order/AuditAugmented.lean
lake env lean -DwarningAsError=true audit/augmented-order/AuditFixture.lean
~~~

## Integer packets from rational elimination

The [integer packet theorem](../../RKCert/ReviewedNative/AugmentedIntegerPacket.lean)
allows generators found by rational elimination. It checks their
scaled integer identities, and cancels nonzero integers **before**
mapping the resulting zero defects into the target ring. In
particular, pivot multipliers need not be invertible in that ring.
The branch transform is checked once per generator and reused for
each graft.

The [Kutta fixture](AuditPacketConcrete.lean) uses a pivot multiplier
of five and proves exact order three over every nonzero commutative
ring inverting six. The order-four failure follows from the native
explicit stage lower bound. Both pinned versions passed; see the
[integer packet replay](INTEGER-PACKET-REPLAY.json). This fixture
checks the interface, not a new Runge–Kutta bound.

~~~sh
lake build RKCert.ReviewedNative.AugmentedIntegerPacket
lake env lean -DwarningAsError=true audit/augmented-order/AuditPacket.lean
lake env lean -DwarningAsError=true audit/augmented-order/AuditPacketConcrete.lean
~~~

The [archived 23-stage ERK11 replay](erk11/README.md) scales the same
certificate to 640 graft pairs and an exact next-order exclusion on both
pins. The generated modules are reproducible, not stored twice.

The [29-stage ERK13 certificate](erk13/README.md) checks exact order
thirteen with the same packet theorem. The [32-stage ERK14 certificate](erk14/README.md)
reuses it with one next-order witness. The [38-stage ERK15 certificate](erk15/README.md)
adds module-level batching for the larger graft calculations. The
[44-stage ERK16 certificate](erk16/README.md) reuses that batching
with finer partitions for the larger literals. The
[50-stage ERK17 certificate](erk17/README.md) uses the same
branch and closure checks, with two witnesses for the next-order
exclusion. All six instances use the [same generator](packet/generate.py), which
writes final Lean modules without intermediate JSON or rewriting
passes.

<a id="generate-and-check-both-packets"></a>

## Generate and check the packets

To prepare the base imports in a fresh checkout, use the
[isolated two-pin bootstrap](../../../tools/RK-VERIFY-BOOTSTRAP.md).

From a checkout containing Git object
`bcd8fc0d5f518415ccec11e7f5e0e7feaa4a5a4a`, use Python 3.11 or newer.
The generator verifies SHA-256 digests before using the archived
basis code, tableau and next-order witnesses. It checks the full
list of module paths and hashes before writing a new `core/` tree.
This step reproduces the sources; it does not run Lean.

~~~sh
set -eu
repo=$(git rev-parse --show-toplevel)
audit="$repo/ai-generated/lean/audit/augmented-order"
work=$(mktemp -d)
for p in 11 13 14 15 16 17; do
  mkdir "$work/$p"
  (
    cd "$work/$p"
    sh "$audit/packet/reproduce.sh" "$repo" "$p"
    sha256sum -c "$audit/erk$p/GENERATED-SHA256SUMS"
  )
done
~~~

## Lean overlay

For orders [15](erk15/README.md), [16](erk16/README.md), and
[17](erk17/README.md), use the
guarded replays rather than adding their large packets to this temporary
overlay. Give each replay an isolated base build and do not run a Lake
build or mutate dependencies in that base until the replay finishes.

The import root of each packet is `core/`, not `core/RKCert/`.
For a targeted build on the checked-in pin, continue in Bash.
Keep the package's `../..` dependency on `RKResearch` intact and
merge the generated `RKCert/` trees into the same source root as
the shared lemmas. This temporary package leaves the checkout alone.

~~~bash
set -eo pipefail
pkg="$work/tree"
lean=ai-generated/lean
native="$lean/RKCert/ReviewedNative"
mkdir "$pkg"
git -C "$repo" archive HEAD -- \
  RKResearch RKResearch.lean lakefile.lean lake-manifest.json lean-toolchain \
  "$lean"/{lakefile.toml,lake-manifest.json,lean-toolchain} \
  "$native"/{RootMomentCuts,BushyMoments,GradedColumns,SufficientGradedFlags}.lean \
  "$native"/{AugmentedOrderCertificate,AugmentedIntegerPacket,AugmentedPacketPivots}.lean |
  tar -xf - -C "$pkg"
cd "$pkg/$lean"
cp "$work"/{11,13,14}/core/RKCert/ReviewedNative/*.lean RKCert/ReviewedNative/
cp "$audit"/erk{11,13,14}/Audit*.lean .
lake build RKCert.ReviewedNative.ERK11Augmented \
  RKCert.ReviewedNative.ERK11AugmentedWitness \
  RKCert.ReviewedNative.ERK13Augmented RKCert.ReviewedNative.ERK14Augmented
for endpoint in Audit11 Audit11Witness Audit13 Audit14; do
  lake env lean -DwarningAsError=true "$endpoint.lean" > "$endpoint.log"
  case "$endpoint" in Audit13) p=13 ;; Audit14) p=14 ;; *) p=11 ;; esac
  diff -u "$audit/erk$p/$endpoint.log" "$endpoint.log"
done
~~~

The [exactness criterion and examples](../../../research/canonical-rk-realization/EXACT-ORDER-WITNESSES.md)
explain when one or several next-grade witnesses are necessary.

The recorded checks are targeted module replays with matching Lean
and Mathlib versions, not a whole-package build. For another pin,
use its corresponding dependency checkout and toolchain together.
