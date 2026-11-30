# Literal zero extension and homogeneous balance on physical sites

A vector on any chosen increasing embedding of finite physical
positions has a canonical linear zero extension. Its reads
at the embedded coordinates are exact, and all other original
coordinates are zero. The extension is injective.

Consequently, fewer scalar homogeneous tests than chosen
physical coordinates always admit a genuinely nonzero supported
original vector. The proof pulls the true linear test back by
the zero extension and uses finite rank-nullity. Neither
barycentric coefficients nor tableau order are assumed.

## Replay

Direct public import: `ERK12PhysicalPaidSlice`. With pinned deps:

    lean -j1 -M2200 -o ERK12PhysicalPaidExtension.olean ERK12PhysicalPaidExtension.lean

Verified in 2.692 seconds on the exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Two unused-simp
lints are harmless. Both endpoints print only `propext`,
`Classical.choice` and `Quot.sound`.
