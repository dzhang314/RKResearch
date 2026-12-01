# The literal three-mask bank from the two-unit core shapes

Each silent internal raw coordinate has its own literal mask. When the
core also contains the equal-valued living unit pair, its earlier living
coordinate represents the single two-row indicator. This uses no
modified or pooled tableau: the second coordinate of that one mask
is the actual terminal. The three earlier source reads measure the
whole core, and the exact total indicator is the sum of the indicated
original coordinate masks.

No mask source can be dead. The raw case would remove an actual zero
column and a zero weight, contradicting the reviewed width-17 ordinary
floor. A dead paired source instead allows the actual weighted prefix
cut; adding the literal terminal column to that mask does not change
its advance. Both cuts were proved separately.

Build `ERK12WidthEighteenMinimumPhysicalMaskBank.lean` after the public
two-unit census, NoDeadSource, and checked ThreeMaskPlacement source.
Pinned Lean 4.36.0 / Mathlib fc4f59e5, -j1, 1.69 s. The printed actual
lemma has only `propext`, `Classical.choice`, and `Quot.sound`. The bank
joins the exact physical premises for chronology but does not by itself
assert the placement of the three sources.
