# Exact cancellation in the SDIRK8 quadratic clock chart

The verified product sums p and q have zero constant terms. Using their
coefficient lists with the initial zero removed, the final check proves
that t times (G20 p_tail + c q_tail) vanishes modulo t²¹. Here G20 is the
previously verified shifted guard product. The check reuses the existing
integer data and needs no new coefficient lists.

Run the driver with selector `w0-clock-jet-terminal-zero`, absolute
`--repo` and `--symbolic` paths, and a fresh absolute `--out` path.
Use the source in `READ.sha256` for `--symbolic`. The driver checks
80 zero coefficients directly, four signed radix residues, and four
norm bounds. It emits only the receipt.

The four Lean decisions check the cancellation independently by radical
coefficient. The restoration theorem uses the already verified reads
to prove the original integer expression is zero, without canceling a
nilpotent factor. The last theorem establishes divisibility by X¹⁸ for
the quadratic clock factor evaluated on the specified literal jet.
This is a local multiplicity certificate, not an exclusion of all
ten-stage tableaux.
