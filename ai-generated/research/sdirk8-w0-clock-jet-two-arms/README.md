# Two product sums of the SDIRK8 clock jet

The two sums p = sU + bP and q = sQ + bV use the previously verified
linear factors and strict-column tapes. The constant terms vanish by a
separate symbolic argument. The numerical certificate checks both sums
modulo time to the 21st power.

Run the driver with selector `w0-clock-jet-two-arms`, absolute
`--repo` and `--symbolic` paths, and a fresh absolute `--out` path.
Use the source in `SYMBOLIC.sha256` for `--symbolic`. Compare the
generated data module against `ORDER.sha256`. The driver checks each
low coefficient by comparing triangular convolution with signed radix
evaluation modulo the 21st power of the radix. A strict norm bound
separates signed coefficients, so neither the driver nor Lean needs
literal values for the high coefficients.

The Lean proof checks the eight radical coefficients separately and
combines their reads in the original quotient model. It does not
compute the remaining guard factor or establish the final cancellation.
