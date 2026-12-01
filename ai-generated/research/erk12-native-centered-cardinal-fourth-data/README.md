# Centered exact coefficient data for the fourth opening

For centered clocks s,t,x the fixed polynomial is
D(X)=33X^5-30X^3+5X and the degree-four factor H(t,X)
has (X-t)H(t,X)=D(X)-D(t). The exact anchored primitive
polynomial, after factoring its double origin, is R(s,X).
The first reduced column uses the exact polynomial difference
quotient U=[R(s,X)-R(t,X)]/(s-t); no division occurs in its
definition. The four coefficient columns are the degree-three
remainders of U, XU, R(t,X), and XR(t,X) modulo H(t,X).
This packet verifies their symbolic identities and all four
column reads at a root of H, over any commutative ring.

The ordinary four-by-four determinant expansion is also checked
independently of those specific columns. This does not claim
unit determinant or original tableau exclusion yet.

Endpoint: `center_fourth_actual_column_reads`.
Direct public imports are Mathlib.LinearAlgebra.Matrix.Determinant.Basic
and Mathlib.LinearAlgebra.Matrix.Notation. Lean 4.36.0 / Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, direct -j1,
checked in 6.714 seconds with [propext, Classical.choice, Quot.sound].
