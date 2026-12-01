# Select the literal last event of a prescribed set of clock labels

The subset of detected physical events of interest is exactly the set
obtained by setting other test features to zero. Given all prescribed
events by an actual measured cut, the last prescribed event uses one
original row and has exactly one prescribed label missing at its input.
The full event set also inserts precisely that row's original clock.
No discarded rows, reindexing, or canonical representative is involved.

Endpoints: `clock_block_events_restrict_features` and
`literal_last_selected_clock_event`. Direct public import:
`ERKNativeClockBlockEventThreshold`. Lean 4.36.0 (611c117b), Mathlib
fc4f59e5, direct `-j1` check 8.222 s. Standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`.
