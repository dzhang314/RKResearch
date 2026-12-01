# Two actual paid primitive relations forbid the one-free constant room

On the actual five fixed model nodes, let f,g be doubly-origin-compatible scalar inputs of degree at most five, f nonzero on the four observed model nodes and g zero there. If the true primitives there read Jf=A(x−a)f and Jg=B(x−a)f with B nonzero, they cannot coexist. Cancel the two primitive columns on those four nodes to get a scalar multiple of the four-root double-anchor lift E; differentiation makes f there a nonzero multiple of E'. Subtract the corresponding explicitly shifted lift from Jg and repeat the double-anchor argument. This makes the checked pole read constant, contradiction. All arguments are forward algebra and original polynomial primitives; the shift itself may be 0 or 1.

Endpoint: `one_free_two_paid_inputs_false`. Public imports `ERK12NativeOneFreeShiftedLift`, `ERK12NativeFixedCompletionJacobi`, `ERK12NativeTwoFreeCardinalColumns`. Direct replay 1.915 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with reviewed dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeOneFreeTwoPaidInputs.olean" ERK12NativeOneFreeTwoPaidInputs.lean

Only propext, Classical.choice, Quot.sound.
