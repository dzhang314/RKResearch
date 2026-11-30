# Exact linear datum and persistent opening tie on an original clock block

Block matching on a true physical prefix is linear in the input datum. If 1−z w matches at a clock and w is not matchable, a scalar-plus-head read (p,q) matches exactly when p z+q=0. If that same tie later ceases matching on a longer literal prefix, both input coefficients are independently read there. This is a monotonic actual-coordinate fact, not a formal model-invariance or lower-bound conclusion.

Endpoints: `blockMatch_two_feature_read_with_tie`, `first_tie_failure_forces_independent_read`. Main import `ERKNativeBlockMatchClockStep`. Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

    lean -j1 -M2200 -o "$FRESH/ERKNativeClockBlockLinearReads.olean" ERKNativeClockBlockLinearReads.lean

1.853 s. Standard axioms only: propext, Classical.choice, Quot.sound.
