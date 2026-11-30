# The measured penultimate constant detection uses an actual original row

Any finite set of labels whose scalar reads are all eventually unmatchable has the following literal count when it starts with at least two labels: there is an original measured row before which exactly two labels are still matchable, and after which only the last label remains matchable. The proof uses the portable 2-to-1 size theorem and the fact that a row can affect only its own clock's block match. It does not assume distinct physical clocks, support dimensions, or a tableau order.

Public imports: ERKNativeBlockMatchClockStep, ERKNativeOneDropTwoToOne and Mathlib.Data.Finset.Card. Replay pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERKNativeBlockMatchPenultimate.olean" ERKNativeBlockMatchPenultimate.lean

Checked 1.205 s; only propext, Classical.choice, Quot.sound.
