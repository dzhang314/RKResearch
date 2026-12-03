# A common linear image cannot increase a relative rank gap

For nested subspaces \(U\le T\) in a finite-dimensional vector
space, the dimension of the image of \(T\) modulo the image
of \(U\) is no larger than \(\dim T-\dim U\). The proof
uses the surjective induced quotient map; it neither restricts
the linear map to a coordinate projection nor requires the
codomain to be finite-dimensional. The field is arbitrary.

Replay the two files in order on Lean 4.36.0 with the pinned
Mathlib. Source and different fresh importer passed in 1.430 s
and 1.098 s with no lint warning. The conclusion depends only
on propext, Classical.choice and Quot.sound.
