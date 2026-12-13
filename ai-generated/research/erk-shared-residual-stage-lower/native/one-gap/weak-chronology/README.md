# One chronological factorization for ERK and DIRK

For a lower-triangular primitive, separate its physical diagonal,
apply the existing strict greedy row factorization, and restore the
diagonal at the retained physical labels. The lower-triangular result
does not assume the first retained row is the origin. The original
strict theorem and its origin condition remain available unchanged.

The adjacent displacement cut also needs only lower triangularity.
The shared cut proof gives a rank jump at width `4k^2` for the weak
primitive. The stronger strict-gap argument keeps its separate
hypothesis. In the width-four test the clocks repeat; in the interior
compression test the retained labels are 1 and 3, and the discarded
row 2 contributes to the off-diagonal entry. These are native matrix
lemmas, not yet a complete certificate for the ordinary DIRK bound.

[Replay receipt](receipt.json): both Lean 4.34.1 and 4.36.0 checked the
tracked 72-module proof and the separate 71-module projection. They use
the same sources except for the projected wrapper and the omitted
`ERKUniform` dependency. Both include `RKFiniteTreeUnits`.
The audits cover the same field and ring conclusions, old public types,
the private import boundary, and the new matrix tests.

For either replay, keep the old
[72-module ledger](../RING-BUILD.tsv) at its published revision and
replace the eight rows listed in the receipt with the corresponding
repository sources. For the 71-module variant, also use the
[field-transfer wrapper projection](../field-transfer/README.md) and
omit `ERKUniform`. Earlier ledgers and receipts remain unchanged.
