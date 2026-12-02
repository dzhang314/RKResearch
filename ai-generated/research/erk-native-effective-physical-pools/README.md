# Detect only genuinely scored clock pools

The number of actual individual nonzero coefficients can be much
larger than the number of nonzero pooled numerical weights. Grouped
consecutive moments detect the finite set of nonzero signed pools
without any positivity. If every remaining nonzero pool is a root
of one nonzero polynomial of degree at most the number of moments,
the separate pools all vanish. This holds over every field and
keeps individual cancellation and original coordinates distinct.
Both exact Lean 4.36 source and fresh audit checked with standard axioms only.
