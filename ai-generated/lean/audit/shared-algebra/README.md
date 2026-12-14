# Shared Lean lemmas for exact order and scalar separation

The [defect-ideal theorem](../../RKCert/ReviewedNative/OrderDefectIdeal.lean)
characterizes when a chosen set of order defects cannot all vanish in
any nonzero coefficient ring where the earlier ones vanish. A proper
ideal gives a counterexample by taking its quotient. The three-witness
example in Lean assumes the displayed integer defect identities, which
the [independent arithmetic replay](../../../research/canonical-rk-realization/EXACT-ORDER-WITNESSES.md)
checks on the actual tableau.

The [scalar separation theorem](../../RKCert/ReviewedNative/ComplementaryMoments.lean)
formalizes the two Cauchy systems in the
[complementary-kernel proof](../../../research/DIRK-COMPLEMENTARY-ZERO-COUNT.md).
It treats arbitrary support and uses only the paid natural-number
denominators. The passage from the word pairings to this scalar
hypothesis and the subsequent stage count remain written mathematics.

From the Lean subpackage, with the matching toolchain and dependencies:

~~~sh
lake build +RKCert.ReviewedNative.OrderDefectIdeal +RKCert.ReviewedNative.ComplementaryMoments
lake env lean -DwarningAsError=true audit/shared-algebra/AuditSharedAlgebra.lean
~~~

The targeted replay on 4.34.1 and 4.36.0 gave identical typed output
and uses only propext, classical choice and quotient soundness.
The receipt records both compiler hashes, dependency revisions and
source hashes. This is not a whole-package check.
