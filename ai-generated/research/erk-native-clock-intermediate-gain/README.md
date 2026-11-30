# Hermite gain across a true invariant intermediate

A linear map charging a subspace U beyond an already-paid lower bank F contributes at most dim(U)−dim(F) additional dimensions modulo the upper bank H. Taking H as original F_(j+1) and using the strict primitive tests in H + A U proves f_(j+1)−f_j ≥ r whenever a clock-invariant U lies between those banks, the upper original polynomial space separates, and 2r ≤ j+1. No ordering on the field or invariance of either endpoint is assumed. Pinned direct replay 8.437 s.

## Direct public imports

- RKCert.ReviewedNative.ForwardNodalGain

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Compile the published dependencies first, and use a fresh first LEAN_PATH. Run:

    lean -j1 -M2200 -o "$FRESH/ERKNativeClockIntermediateGain.olean" ERKNativeClockIntermediateGain.lean

All displayed endpoints reported only propext, Classical.choice, Quot.sound. This is a module-style pinned Mathlib replay, not a standalone Init check.
