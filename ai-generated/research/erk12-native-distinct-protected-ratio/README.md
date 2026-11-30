# Strict top visibility and late shadow silence

A top-visible six-slot paid strict path has nonzero chronological diagonal head of each actual Krylov vector. Combine the original h payments, the zero third and fourth taps, literal terminal silence and the protected penultimate h/b ratio to force h+t bY to vanish on actual slots 2 through 5, indexed from zero, with t=Y(4). Pinned direct replay 1.820 s (unused section variable lint only).

## Direct public imports

- ERK12RawProtectedReadBase
- RKCert.ReviewedNative.RowAnnihilator

Replay this module with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, building the public dependencies first. Use a separate output directory as the first LEAN_PATH entry. The direct invocation was:

    lean -j1 -M2200 -o "$FRESH/ERK12RawDistinctProtectedRatio.olean" ERK12RawDistinctProtectedRatio.lean

The displayed endpoint axiom checks reported only propext, Classical.choice, and Quot.sound. Module-style pinned Mathlib verification; not a standalone Init replay.
