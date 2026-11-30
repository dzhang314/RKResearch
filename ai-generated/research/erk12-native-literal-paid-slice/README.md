# Literal physical slice of transported paid words

The slice follows an increasing embedding from consecutive ordinal
positions into original physical coordinates. Its advance is the
literal submatrix of the **actual descended** linear advance on
those coordinates. The underlying field is arbitrary. Strictness is
inherited from original chronological causality; applying the
submatrix agrees exactly with original restriction for every
genuinely supported input, including signs and zero coordinates.
Every scalar output row also restricts by exact finite summation.

For a final segment of a physically supported paid retraction,
the current advance preserves that exact selected support. Hence
any finite word of advances and clock factors restricts literally.
The clock factor is always the **restricted true original diagonal**,
not the row sums of the shortened slice matrix. In particular,
neither ordinary order of the slice nor permission to take products
of two different transported columns is inferred.

## Replay

Direct public import: `ERK12RetainedSuffixGeometry`. Private tactic
and matrix dependencies are loaded in the source. Compile with the
same pinned dependencies and `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12PhysicalPaidSlice.olean ERK12PhysicalPaidSlice.lean

Verified without diagnostics in 2.182 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The four
public endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
