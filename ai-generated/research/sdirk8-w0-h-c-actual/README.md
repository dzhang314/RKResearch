# Quadratic W=0: complete H.c read at width 32

The generic result assembles the four checked radical limbs and
preserves the signed product of the original truncated arms. The
physical specialization uses the already verified arm read on the
literal width-32 quotient. Both modules compiled twice on stock Lean
4.36.0 with byte-identical compiled artifacts and the included audits.
Neither module uses a new closed computation.

All three cross-product coordinates now have physical Lean reads.
The dot products and the remaining residual fits are separate.
