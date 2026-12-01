# Anchored quintic equality on five nonzero model clocks

`anchored_quintics_equal_of_five_model_reads` earns equality of literal
polynomials, not just equality in the model quotient: add their common
genuine origin zero to the five distinct nonzero reads, then use
six-point interpolation for exact degree at most five. No Rosenbrock or
tableau assumption is used.

Direct public import: `ERKNativeFinitePolynomialMultiplier`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 6.804 s.
Standard axioms only: `propext`, `Classical.choice`, `Quot.sound`.
