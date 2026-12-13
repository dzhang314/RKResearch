# Quadratic W=0: symbolic ingress for the second residual

The first two modules give exact reads for the two linear factors
and restore the three leading time zeros of the determinant and dot
tapes. The last two verify the denominator palette and read the
original second-residual target with the scale kept outside.
Restoring the time factor uses multiplication, not cancellation.

Stock Lean 4.36.0 compiled all four modules twice with byte-identical
artifacts. The affine proof explicitly casts the fixed integer before
specializing the generic theorem, and the prefix length closes by
reflexivity. Neither repair changes a definition, theorem statement,
or Lean option. The attached audits cover all 18 named theorems.
No new coefficient-bank or residual comparison is included.
