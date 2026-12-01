# Empty common-root model support fails at the literal last fixed residual

If all five fixed labels lie in the measured residual hull at an allowed
degree budget, look back to the literal last fixed residual. Another
fixed label was already measured, so a genuine free common head is
impossible at that earlier input. The exact all-begun scalar advance
then pays the last surviving fixed cardinal into a weight zero on an
earlier fixed label, contradicting its exact primitive.

Endpoint: `actual_common_all_fixed_models_already_residual_false`.
Public imports: `ERK12WidthEighteenCommonAllBegunResidualFlag`,
`ERK12WidthEighteenCommonFreeResidualForeign`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` 1.488 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
