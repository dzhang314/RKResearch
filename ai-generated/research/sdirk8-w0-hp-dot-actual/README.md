# Quadratic W=0: physical H dot P read

The assembled dot tape evaluates to the existing (8d^8)-scaled
determinant in column order ((1,0,3)), on the literal 32-slot
physical quotient. No new numerical decision or residual fit is
included.

The first source attempt lacked the namespace exposing the determinant.
Adding that namespace (with no theorem or option change) resolved the
error and the secondary elaboration timeout. Stock Lean 4.36.0 then
compiled the module twice with byte-identical artifacts and the
included axiom audit.
