# Exact forward scalar inclusion pays every target read

The bounded polynomial input and target have the same source dimension. The ordinary anchored primitive grid read is injective provided the input head is nonzero on more than the degree bound many fixed nodes, so forward inclusion gives equality of the image subspaces. No injectivity of the shifted target at a completing model node is assumed. The true anchor formula and exact interpolation then bind every target to a degree-four lift with a derivative read in the original input family. A missing model is permitted whenever the remaining active support suffices.

Endpoints: `anchored_grid_inclusion_pays_every_target`, `anchored_grid_forward_gives_derivative_family`. Public imports `ERK12NativeAnchoredScalarAdvance`, `ERK12NativeAnchoredDerivativeFamily`, `Mathlib.LinearAlgebra.FiniteDimensional.Basic`. Direct replay 1.641 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeAnchoredScalarSurjection.olean" ERK12NativeAnchoredScalarSurjection.lean

Only propext, Classical.choice, Quot.sound.
