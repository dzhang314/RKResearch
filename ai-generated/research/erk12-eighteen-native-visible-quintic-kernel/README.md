# Actual visible-quintic raw kernel stays fixed through grade six

For original strict Fin18, original HasOrder 12, f6=7, and explicitly nonzero actual diag(b) image of F5, the literal raw sextic kernel equals the literal raw quintic kernel. Either of the two real one-dimensional original increments would violate a different guard if it added a raw direction: the first would make the already visible quintic image clock invariant inside an annihilator with no localized row; the second would force the original NoLivingSpill premise. The generic erased-complement lemma constructs the actual image lift explicitly. Pinned replay 1.946 s (unused section-variable lint only).

## Direct public imports

- ERK12WidthEighteenSpillSpread
- ERK12WidthEighteenReverseBand

Replay on exact pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenVisibleQuinticKernel.olean" ERK12WidthEighteenVisibleQuinticKernel.lean

The displayed endpoints report only propext, Classical.choice, Quot.sound. Not a standalone Init test or entire width exclusion.
