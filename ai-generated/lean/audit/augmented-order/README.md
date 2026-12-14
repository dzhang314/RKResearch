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
