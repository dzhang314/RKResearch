# Exact origin monomial switch

For the smallest monomial profile z=kX, the inverse anchored
primitive ratio equals 1/x+132 D'(x) at a root of the monic
fixed quintic D. If four of the five true roots read this ratio
as an affine polynomial Q, the degree-four polynomial
N=1+132(XD'-5D)-XQ vanishes at them. Its coefficients at
degrees four and three are 330 and -600. The omitted fixed
root gamma would therefore satisfy 330(gamma-5/2)=-600,
forcing gamma=15/22. Exact evaluation rules that clock out as
a root. This is field-uniform in characteristic zero.
No split-prime table or numerical root approximation is needed.

Endpoint: `fixed_origin_monomial_affine_off_one_false`.
Direct public imports, in order:
`ERKNativeAnchoredFixedProfilePole`,
`ERK12NativeFixedCompletionJacobi`,
`ERK12NativeFourModelAnchoredLift`.

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, direct -j1,
checked in 3.592 seconds with [propext, Classical.choice, Quot.sound].
