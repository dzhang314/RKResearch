# Two-node weighted pairing for arbitrary finite affine phases

The pairing of any two affine functions on a finite weighted set depends only on the zeroth, first, and second moments. If the first and second moments are both nonzero, the entire pairing is preserved by matching those moments at the old zero baseline and one new nonzero node. The weights may be signed or zero, and physical sites may repeat a phase. This extends the earlier scalar triple calculation to every finite feature, including the actual four-site shape.

When the old second centered moment is zero and the first is nonzero, the alternate baseline can be made entirely explicit. If the zeroth moment is nonzero, take three times the first divided by the zeroth; otherwise choose one. The new first and second moments are then nonzero over any field in which 2 and 3 are nonzero. This is a scalar decision only. Preserving strictness when reparametrizing a physical tableau, true rooted profiles, and its unary defect is separate.

Both ordered source/audit checks passed on Lean 4.36.0 with the fixed serial limits and already loaded Mathlib imports. No new assumptions or axioms beyond the standard three are used.
