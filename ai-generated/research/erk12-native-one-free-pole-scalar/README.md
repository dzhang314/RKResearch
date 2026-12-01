# Exact one-free polynomial lift read and two-pole obstruction

The checked scalar Jacobi equation converts the differentiated shifted lift into the ratio 3−2a/gamma+(x−a)(2/(1−x)−2/(x−gamma)), in multiplied form against the actual derivative. Its nonconstant part cannot become constant at four appropriate distinct nodes: after clearing the two explicit nonzero denominators, the degree-two polynomial would vanish identically, forcing a=1 and a=gamma by evaluation at those distinct poles. The shift itself may be 0, 1, gamma, or any other field value. The nonzero-node and characteristic-zero guards are stated exactly where used.

Endpoints: `anchored_free_shift_pole_read`, `anchored_free_two_poles_not_constant`. Public import `ERKNativeFinitePolynomialMultiplier`. Direct replay 2.470 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with reviewed dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeOneFreePoleScalar.olean" ERK12NativeOneFreePoleScalar.lean

Only propext, Classical.choice, Quot.sound.
