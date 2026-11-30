# Two original measured rows per model clock and the first two literal completions

Each selected numerical label with exactly two original prefix rows admits a sorted pair of those original Fin18 indices. Its earlier row is its opening, its later row its completion; the proof records exact coverage of every physical original row in that fibre. Distinct numerical labels have different completion indices. Finite minimum selection gives the first two actual completions and bounds all remaining completion indices. There is no assumption that a completion clock is numerically earlier or that all openings precede the first completion.

Public imports: ERK12WidthEighteenPrefixLocalTwoSlots, Mathlib.Data.Finset.Max. Replay on pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenPentaPairChronology.olean" ERK12WidthEighteenPentaPairChronology.lean

Direct 2.376 s. Both selectors use only standard axioms. The generic selector itself does not require characteristic zero.
