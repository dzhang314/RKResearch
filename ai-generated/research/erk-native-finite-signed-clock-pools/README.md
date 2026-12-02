# Signed clock pools on original coordinates

For a finite original array, pool the coefficient at each actual abscissa,
including zero and including repeated physical rows. The pool moment equals
the individual-row moment. Over any field, consecutive scalar moments
detect every separate pool if the number of possible weighted clock labels
is no larger than the number tested. The proof evaluates the Lagrange
cardinal polynomial for each actual label; no positivity, distinct physical
row hypothesis, or normalisation of the weights is needed.

This generic scalar bridge makes no root-tree, order, stage, or tableau
claim. No external proof sources beyond the declared stock Lean/Mathlib
imports are required. Replay first the source, then the fresh consumer
in SOURCE_ORDER.tsv, with Lean 4.36.0 and the repository's pinned Mathlib
cache. All three endpoint checks use only propext, Classical.choice and
Quot.sound. Worker measurements were 3.111 s and 0.965 s.
