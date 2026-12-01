# Exact independent finite free scalar reads and anchored interpolation

The linear model read map takes a degree-bounded polynomial and an
independent value at every specified actual free model label.
Off the free set it evaluates the calibrated weight times the
polynomial, while at a free label it evaluates only its own free
coordinate. A second literal linear map reconstructs the unique
anchored quintic from five distinct nonzero model values, with
degree and origin zero proved. No ordinary order or weighted
nonvanishing is needed for these two linear maps.

Endpoints: `literal_free_model_flag_read_at`,
`literal_anchored_read_interpolation_eval`.
Direct public imports: `ERK12NativeAnchoredScalarAdvance`,
`ERK12NativeAnchoredQuinticModelEquality`,
`Mathlib.LinearAlgebra.Dimension.Constructions`,
`Mathlib.LinearAlgebra.Prod`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct -j1 1.853 s.
Only propext, Classical.choice, Quot.sound.
