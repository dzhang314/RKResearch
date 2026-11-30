# Exact independence of two read coefficients over a core

For an actual finite-dimensional column space spanned by U plus two specified read vectors, local rank gain two is equivalent to every linear combination of those reads in U having both coefficients zero. Includes all zero and proportional read degeneracies. No tableau assumptions occur here.

Endpoint: `two_read_relative_rank_iff_coefficient_independence`. Public import `ERKNativeTwoReadCapacity`. Direct replay 1.631 s.

Exact pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERKNativeTwoReadIndependence.olean" ERKNativeTwoReadIndependence.lean

Only propext, Classical.choice, Quot.sound. No compiler or numerical trust leaf.
