# Staged strict W/W front–front coefficient read

Only the temporal coefficient at degree two is certified here. Three
affine rows are checked in separate kernel computations before their
rear-power join. The resulting Lean source preserves the original full
cell literal and polynomial interpretation.

For the independent arithmetic replay, run the included generator against
the pinned main checkout, original I38 witness receipt, strict W/W receipt,
and exact prior single-cell Lean source, with a new output directory.
The hashes of all inputs, including the prior source, are in the receipt.
Use a 256 MiB virtual-memory cap and 9 s timeout with a 1 s kill grace.
The generated source and checked-in source differ only in whitespace
around the inequality in the exponent-bound lemma.

This is a single coefficient certificate, not the completed I38 lift
or the end-to-end ten-stage exclusion.
