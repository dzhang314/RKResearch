# Pure full-support small completion when all commutator reads vanish

If the true leading lift reads for the first s input powers vanish, the clock commutator has no rank-one term. Iterating it through s=1 or 2 gives a degree-equality test on five nodes: the derivative read of the unit input must be a scalar multiple. Its exact anchored polynomial equation then contradicts the lowest genuinely nonzero coefficient at any nonzero completing model node. The activated lift is shown nonzero on a different true model node. No Jacobi identity, real numerical fit or compiler leaf is used.

Endpoints: `anchored_eigen_shift_ne_zero_false`, `full_support_small_completion_zero_reads_false`. Main import `ERK12NativeAnchoredDerivativeFamily`. Direct replay 3.774 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeCompletionZeroRead.olean" ERK12NativeCompletionZeroRead.lean

Only propext, Classical.choice, Quot.sound.
