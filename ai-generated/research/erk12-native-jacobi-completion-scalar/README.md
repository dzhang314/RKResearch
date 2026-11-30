# Exact pointwise Jacobi derivative reduction

Given x^2 u=z p, z r=x^2 d, the derivative of the quotient identity and the stated exact Jacobi equation, the normalized anchored primitive derivative has the exact three parts: (x-a)p' + p, the pointwise multiplier (x-a)(2/(1-x)-r'/r)p, and the residual (x-a)v-t r. Nonzero x, 1-x, r and z are explicit; no generic pivot or solver leaf is used.

Endpoint: `jacobi_completion_node_read`. Public field basics plus private FieldSimp, LinearCombination and Ring imports. Direct replay 1.592 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeJacobiCompletionScalar.olean" ERK12NativeJacobiCompletionScalar.lean

Only propext, Classical.choice, Quot.sound. No compiler or numerical trust leaf.
