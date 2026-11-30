# Exact anchored scalar input and support-aware primitive injectivity

On five nonzero scalar model nodes, the true degree-five anchored interpolant is X times the degree-four interpolant of the prescribed values divided by X. Its degree and zero origin are verified. The primitive value map on weighted bounded polynomials of degree <=s is injective if the fixed weight is nonzero on more than s selected model nodes. Proof: equal true primitive grid reads give equal scalar inputs by the previously checked double-origin inverse, then equality of the bounded polynomials by the selected active labels. Full nonzero support is not required.

Endpoints: `anchored_grid_input_val`, `anchored_grid_primitive_read_injective`. Public imports `ERK12NativeAnchoredGridPrimitive`, `Mathlib.RingTheory.Polynomial.Basic`. Direct replay 1.995 s, exact module-style pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeAnchoredScalarAdvance.olean" ERK12NativeAnchoredScalarAdvance.lean

Only propext, Classical.choice, Quot.sound.
