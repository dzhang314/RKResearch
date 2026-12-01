# First literal block failure between two physical cuts

`literal_first_block_match_failure` selects one actual row between an
earlier clear cut and a later failed cut. Both cuts are original
chronological indices; it yields the one-step change, that row's
actual numeric clock, and clear-before/loud-after on the prescribed
physical feature. No masks of earlier peers are discarded.

Direct public import: `ERKNativeClockBlockEventSet`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 2.106 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
