# Adaptive ERK comparison over local rings

The [Lean comparison theorem](../../RKCert/ReviewedNative/LocalSpine.lean)
verifies that the output-dependent selector in the
[local-ring proof](../../../research/canonical-rk-realization/LOCAL-SPINE-UPPER.md)
determines all rooted weights. It uses the same weighted-prefix
induction as the earlier [unit-subdiagonal comparison](../unit-spine/README.md),
with the omitted tests discharged in a quotient. In fact the
weighted-prefix theorem allows any ideal below the Jacobson radical.
The earlier theorem names and signatures are unchanged.

Both pinned toolchains, Lean 4.34.1 and 4.36.0, checked identical
sources and gave the same audit output. The number and optimality of
the tests remain written deductions.

From the matching Lean subpackage:

~~~sh
lake build +RKCert.ReviewedNative.LocalSpine
lake env lean -DwarningAsError=true audit/local-spine/AuditLocalSpine.lean
~~~
