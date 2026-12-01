# Exact off-free-node shifted primitive lift

If D=(X−gamma)T and T has degree four, put p=(X^2 T)'. The canonical lifted polynomial V=(X−a)p−(2a/gamma)XD has degree at most six and both origin value and derivative zero. On fixed D nodes V=(x−a)p. On the four remaining simple nodes its derivative is the exact checked one-free two-pole ratio times p, with p nonzero. No new reverse-order assumption is used.

Endpoints: `one_free_shifted_lift_anchored`, `one_free_shifted_lift_pole_read`. Public imports `ERK12NativeOneFreePoleScalar`, `ERK12NativeFourModelAnchoredLift`, `ERK12NativeAnchoredDerivativeFamily`. Direct replay 8.094 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with reviewed dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeOneFreeShiftedLift.olean" ERK12NativeOneFreeShiftedLift.lean

Only propext, Classical.choice, Quot.sound.
