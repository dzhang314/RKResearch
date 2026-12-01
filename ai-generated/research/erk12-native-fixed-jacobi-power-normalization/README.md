# Normalize the linear flag's Jacobi profile

Five true reads identify the degree-at-most-four polynomial
(1-X)^2 R with a nonzero multiple of (X-1)^n. Its double
root at 1 rules out n=0 and n=1. Cancel the exact square
to obtain R=k(X-1)^d with d=0,1,2. This closes the power
normalization for the full-support linear flag; it does not
assume that an arbitrary pointwise fit extends to a polynomial.

Endpoint: `fixed_jacobi_small_flag_normalize`. Direct
public imports: `ERK12NativeNonzeroReadSmallFlagProfile`,
`ERK12NativeFixedCompletionJacobi`. The pinned direct -j1
Lean 4.36.0 check with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
took 1.736 seconds and printed just
[propext, Classical.choice, Quot.sound].
