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
