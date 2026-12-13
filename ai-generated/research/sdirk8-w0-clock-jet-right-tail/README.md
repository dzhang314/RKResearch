# Complete clock-jet right factor

Together with the previously checked coefficient of z, this certificate
gives the four radical coefficients of d Q₂ − Affine Q₀ in the truncated
time ring. It does not calculate the other factors or prove the final
clock-jet cancellation.

Run `exact-w0-clock-jet-right-tail.py` with selector
`w0-clock-jet-right-tail`, absolute `--repo` and `--symbolic` paths,
and a fresh absolute `--out` directory. `SYMBOLIC.sha256` identifies the
symbolic source. Compare the generated modules against `ORDER.sha256`.
The driver pins the earlier certificate and reads the common inputs once.
It checks the three remaining coefficients by comparing exact convolution
with signed radix evaluation, without recomputing the earlier result.

Lean checks the three packed equalities separately; the final module
substitutes all four coefficients into the original truncated model.
