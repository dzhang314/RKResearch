# Exact kth literal physical clock event

The event set is the actual original block-matching failure set. At the first prefix with at least k actual distinct failures, the predecessor has exactly k−1, the new prefix exactly k, and the new failure has the new physical row's clock. All increments are literal one-step insertions. Repeats and dormant stages are preserved.

Endpoint: `literal_clock_block_event_threshold`. Public import `ERKNativeClockBlockEventSet`. Direct replay 1.459 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with reviewed dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERKNativeClockBlockEventThreshold.olean" ERKNativeClockBlockEventThreshold.lean

Only propext, Classical.choice, Quot.sound.
