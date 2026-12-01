# Saturated finite numerator reduces to an exact scalar factor

A polynomial of degree at most the cardinal of a finite root set
that vanishes on every point in that set is the exact clock product
times a scalar. The scalar can be zero. No assumed nonzero leading
coefficient or floating root calculation is used.

Endpoint: `finite_clock_saturated_numerator_eq_scalar`.
Direct public import: `ERKNativeFiniteClockFactors`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 4.822 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
