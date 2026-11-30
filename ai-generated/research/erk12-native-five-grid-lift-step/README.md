# Exact finite-grid quotient and anchored derivative clock step

A polynomial vanishing on the full distinct grid of a monic polynomial is divisible by it, by applying degree separation to the actual monic remainder. The padded product top coefficient remains exact when either degree drops.

On five distinct roots of a monic quintic D, if U,V have degree at most four and V(x)=x U(x), then V=X U−u4 D with u4=[X^4]U, by exact degree-four separation. Differentiating the doubly anchored polynomial X^2 V at the five stated nodes gives the genuine rank-one correction to the clock multiplication derivative. This is purely field-level finite-grid algebra, not a tableau order or chronology assumption.

Endpoints: `exact_quotient_on_full_monic_grid`, `five_grid_degree_four_clock_lift`, `five_grid_anchored_clock_commutator`. Main import `ERKNativeFinitePolynomialMultiplier`. Direct replay 1.882 s.

Exact pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeFiveGridLiftStep.olean" ERK12NativeFiveGridLiftStep.lean

Only propext, Classical.choice, Quot.sound. No compiler or numerical trust leaf.
