# Exact endpoint restriction before any real sign comparison

`fixed_full_support_small_flag_shift_endpoint`: on the exact
five-root Jacobi grid with labels off zero and one, a fully supported
paid degree-one or degree-two derivative flag shifts only by zero
or one. Use the checked zero/visible top-read profiles separately.
This restriction is characteristic zero, with no assumed ordering
or positive nodes.

Direct public imports: `ERK12NativeZeroReadSmallFlagProfile`,
`ERK12NativeNonzeroReadSmallFlagProfile`, `ERK12NativeFixedCompletionJacobi`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.162 s.
Standard axioms only: `propext`, `Classical.choice`, `Quot.sound`.
