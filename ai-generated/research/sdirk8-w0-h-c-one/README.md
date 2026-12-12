# Quadratic W=0: first H.c radical limb

The signed arms use (U_aR_b-U_bR_a). Each rear tape is restricted
to 32 time coefficients, so the two full arms occupy 60 and 59 slots.
For the zero-based radical limb 1 the fold is (r_1-r_5). The packet
retains 32 coefficients and carries 28.

The bounded replay used 7,304 scalar products, 552 packed products,
and no divisions. It compared independent scalar and packed
convolutions. Stock Lean 4.36.0 checked the symbolic ingress, data,
and single closed comparison twice with byte-identical artifacts.
The archived audits include the physical scaling of the two arms.
No full H.c tape, dot product, or residual is proved.

Reproduce from the repository root with selector `h-c-one` and
a fresh absent output path.
