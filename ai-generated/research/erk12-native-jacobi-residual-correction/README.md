# True monic quotient and paid Jacobi residual degree

For the actual five-node anchored family, choose U by interpolation of z P / X^2 and apply the exact monic clock lift to the shifted values. The relation R U=P D'+D S is a genuine polynomial quotient. At padded degree s+5, its coefficient equality removes the top term of (X−a)S−[X^4]U R, including all lower-degree and zero pivots. The checked pointwise Jacobi derivative formula then gives the exact multiplier (X−a)(2/(1−X)−R'/R) as an endomorphism of the same bounded degree-s scalar grid family. Nonzero roots, displacement from 1, simple derivative and true full support are explicit.

Endpoints: `jacobi_residual_correction_degree`, `jacobi_anchored_family_multiplier_preserves`. Public imports `ERK12NativeAnchoredDerivativeFamily`, `ERK12NativeJacobiCompletionScalar`. Direct replay 2.732 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeJacobiResidualCorrection.olean" ERK12NativeJacobiResidualCorrection.lean

Only propext, Classical.choice, Quot.sound.
