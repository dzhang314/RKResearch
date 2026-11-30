# Portable chronological 2-to-1 size step

A nonnegative integer function whose size drops by at most one on each measured step must pass through an exact 2-to-1 step if its initial size is at least two and its final size at most one. No other monotonicity is needed.

The standalone module uses Init and Init.Omega only. Verified using stock Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The log records only propext, Quot.sound or also Classical.choice (4.37 RC), with no compiler trust axiom. Replay in any of the four stock environments:

    env -u LEAN_PATH lean -j1 ERKNativeOneDropTwoToOne.lean

The one-drop property for actual distinct constant-detector fibres is a separate lemma.
