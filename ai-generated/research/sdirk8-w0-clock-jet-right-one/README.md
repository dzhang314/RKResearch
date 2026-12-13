# One clock-jet right-factor coefficient

This certificate checks the coefficient of z in the reduced radical basis
of the right factor d Q₂ − Affine Q₀, with time truncated at degree 21.
It does not check the other three radical coefficients or prove the final
clock-jet cancellation.

From the repository root, run the driver with selector
`w0-clock-jet-right-one`, absolute `--repo` and `--symbolic` paths,
and a fresh absolute `--out` directory. `SYMBOLIC.sha256` identifies the
symbolic source. Compare the generated files against `ORDER.sha256`.
The driver separates the low 21 coefficients from the 18 carry
coefficients, checking signed convolution against independent radix
evaluation. Stock Lean 4.36.0 checks the corresponding packed equality
and substitutes it into the original truncated integer model.
