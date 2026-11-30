# The actual original origin is living in the all-raw quintic sharp branch

Under actual strict width 18, original HasOrder 12, f6=7, and explicitly F5⊂ker diag(b), the literal physical first weight is nonzero. If it were zero, selecting the other nine raw coordinates retains at least four of the original five distinct h-active raw labels and keeps the same rank-four h tests. The resulting numerical E6_raw would be only dimension five despite equaling the true anchored rank-six raw pure bank. The alternate selector only suppresses a physical row from a rank computation; the original tableau, h and ordinary rooted order are unchanged. Pinned replay 1.649 s (deprecated syntax lints only).

## Direct public imports

- ERK12WidthEighteenAllRawCensus

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and a fresh first LEAN_PATH after building the recorded imports:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenAllRawOrigin.olean" ERK12WidthEighteenAllRawOrigin.lean

All endpoint axiom checks reported only propext, Classical.choice, Quot.sound. Pinned Mathlib only; no standalone Init or whole width-18 exclusion claim.
