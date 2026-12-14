# Compare explicit tableaux by weighted prefixes

The [Lean module](../../RKCert/ReviewedNative/UnitSpine.lean)
formalizes the [direct comparison proof](../../../research/canonical-rk-realization/UNIT-SPINE-READS.md).
For explicit stage matrices with unit first subdiagonals, it uses all
tall reads and a set of fork reads determined by the left output
weights. The prefixes then agree after multiplication by the
corresponding output weight. This suffices to compare **all** rooted
weights, including when the two tableaux have different widths.
No field or factorial inverses are required.

Checked on Lean/Mathlib 4.34.1 and 4.36.0 with identical typed audit
output and only standard axioms. From the Lean subpackage:

~~~sh
lake build +RKCert.ReviewedNative.UnitSpine
lake env lean -DwarningAsError=true audit/unit-spine/AuditUnitSpine.lean
~~~

The exact fixed-list lower bound and the optimality calculations in
the linked mathematics are not part of this Lean replay.
