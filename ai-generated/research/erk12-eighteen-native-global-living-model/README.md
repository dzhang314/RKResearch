# Actual global living-clock localization in the sharp all-raw chart

For an original strict Fin18 HasOrder 12 candidate with sharp f6 = 7 and F5 entirely raw, every original living clock, including those after the measured cut, is 0, 1, or a true zero of the fixed quintic D. The pooled ordinary weight at unit clock is exactly 1/42. These hold without assuming that the terminal head numerator is zero, and without supplying any retained cut, spill, or head representation. The theorem derives the required actual data internally from the independently verified original fold/late-spill and one-head results. The arithmetic is valid in any characteristic-zero field.

An independent conditional theorem about the actual terminal relation additionally proves alpha=0 whenever its true spill has a nonzero weighted read at any nonunit living row. It does not claim alpha vanishes when the two living spill peers are at unit. The theorem concerns physical weights and true original labels, not quadrature order of a quotient. Neither conclusion is a width-eighteen exclusion.

Direct public imports: ERK12WidthEighteenPooledModelEquation, ERK12WidthEighteenQZeroRawOpening (generic actual chain head membership only), and ERK12WidthEighteenAllRawLateSpill. Replay pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenLivingModelGlobal.olean" ERK12WidthEighteenLivingModelGlobal.lean

Direct check 1.957 s, only propext, Classical.choice, Quot.sound.
