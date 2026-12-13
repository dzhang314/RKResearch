# Lean proof of the extra ordinary explicit stage

An explicit Runge–Kutta tableau of ordinary rooted order \(p\ge14\) over any nonzero commutative unital ring has at least \(2p-5\) stages. The order conditions are denominator-cleared. No characteristic-zero or domain assumption is needed. This certifies the linear floors **23, 25, 27, 29, 31, 33, 35** at orders 14–20. The [additional large-order terms and weighted bound](../../README.md) remain independently reviewed written results.

The forward count now has one implementation for both linear bounds. At the last nonzero output weight, the additional stage comes either from a nonzero first reflected primitive or from six independent reflected directions that annihilate the required forward tree space. The ring endpoints reuse the existing maximal-ideal residue-field transfer theorem in `RKCert.ReviewedNative.ERKUniform`. The \(2p-6\) theorem at \(p\ge12\) retains its name and statement.

- Ring theorem: `RKResearch.Certified.Graded.ForwardPaid.order_two_mul_sub_five_le_stages_ring` in [RKPaidTwoJumpPlusOneBound.lean](RKPaidTwoJumpPlusOneBound.lean).
- Generic count: `order_two_mul_sub_five_le_stages_of_paid` in `RKCert.ReviewedNative.Chronological.ERKTwoJumpPlusOne`.
- Reflected rank: `RKResearch.Certified.Graded.Reverse.BackwardPaid.reflected_pure_six` in [RKPaidReflectedTwoJump.lean](RKPaidReflectedTwoJump.lean).

## Reproduction

Use the [pinned Lean 4.36 environment](../README.md) and the exact [first-party source list](RING-BUILD.tsv). Copy each file to the path for its module (replace dots with slashes and append `.lean`), verifying its SHA-256, then compile in listed order with the output directory first on `LEAN_PATH`. Run `leanchecker --verbose RKPaidTwoJumpStageBound` and `leanchecker --verbose RKPaidTwoJumpPlusOneBound` as separate processes in that environment, and elaborate the [endpoint audit](AuditPaidTwoJumpPlusOneBound.lean). The audit reports only `propext`, `Classical.choice`, and `Quot.sound`. Other Lean versions have not been checked for this result.

The [original two-jump build](https://github.com/dzhang314/RKResearch/tree/affb3db6951abb4e34123ce178ecbd3a13614dc0/ai-generated/research/erk-shared-residual-stage-lower/native) remains reproducible at its pinned revision. Its receipts are historical and must not be checked against the refactored sources on `main`.
