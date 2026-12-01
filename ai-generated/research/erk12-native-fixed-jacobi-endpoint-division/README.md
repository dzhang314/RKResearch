# Fixed Jacobi endpoint division

At the unit endpoint the exact monic fixed quintic D and its
first two derivatives read 1/132, 20/132, and 240/132. Thus
D' - T_d D is divisible by (X-1)^d for d=0,1,2 and
T_d=0,20,180-160X respectively. Its exact quotient has degree
at most four. The twice-rooted case is paid by the first and
second Taylor reads, not by pointwise division or any modular
certificate. Characteristic zero is explicit.

Endpoints: `fixed_completion_jacobi_endpoint_values` and
`fixed_jacobi_reciprocal_power_quotient`. Direct public imports:
`ERK12NativeFixedCompletionJacobi`, Mathlib.Algebra.Polynomial.Div.
The pinned Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
direct -j1 check took 2.756 seconds and printed only
[propext, Classical.choice, Quot.sound].
