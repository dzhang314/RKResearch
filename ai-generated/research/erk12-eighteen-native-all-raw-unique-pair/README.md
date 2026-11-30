# A unique physical equal-clock living pair in the all-raw sharp branch

Under actual strict width 18, original HasOrder 12, f6=7, and explicitly F5⊂ker diag(b), eight physically living original rows have seven distinct living clocks. Removing one member of the known repeated pair preserves the clock image, so the remaining seven rows are injective. Every nontrivial original living clock equality uses exactly that same pair (up to orientation). No claim is made about the repeated clock or any raw clock collisions. Pinned replay 1.363 s.

## Direct public imports

- ERK12WidthEighteenAllRawCensus

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and a fresh first LEAN_PATH after building the recorded imports:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenAllRawUniquePair.olean" ERK12WidthEighteenAllRawUniquePair.lean

All endpoint axiom checks reported only propext, Classical.choice, Quot.sound. Pinned Mathlib only; no standalone Init or whole width-18 exclusion claim.
