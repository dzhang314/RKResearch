# Shifted guard product for the SDIRK8 clock jet

Let G be the product of the already verified rear guard and the first
opening coefficient. The checked lists give G through time degree 19.
The Lean theorem states tG = tG20 in the ring where t²¹ = 0. It makes
no claim about the standalone degree-20 coefficient. The previously
verified zero constant term of p makes this enough to replace G in Gp,
without canceling t.

Run the driver with selector `w0-clock-jet-guard-product`, absolute
`--repo` and `--symbolic` paths, and a fresh absolute `--out` path.
Use the source in `SYMBOLIC.sha256` for `--symbolic`. Compare the data
module against `ORDER.sha256`. The driver checks signed radix
evaluation against truncated convolution and reads the existing
guard literals without re-evaluating the guard formula.

This certificate does not establish the final cancellation.
