# Select the genuine next physical clock-block failure

For fixed read data indexed by clock, the event set consists only of actual measured failures in the blockwise prefix mask. It is monotone. At a one-row advance, any change is exactly insertion of the newly measured true numerical label. Given a strictly later changed endpoint, choose the least change at or after the given starting prefix: the pre-event set is exactly the starting plateau and the after-set is its one-clock insertion. Repeated physical labels and unchanged steps remain allowed.

Endpoints: `clock_block_event_set_grows_by_exactly_one`, `clock_block_event_set_next_step`. Main import `ERKNativeClockBlockLinearReads`; public Mathlib finite cardinal and natural find imports. Direct replay 1.487 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERKNativeClockBlockEventSet.olean" ERKNativeClockBlockEventSet.lean

Only propext, Classical.choice, Quot.sound.
