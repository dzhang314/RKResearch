# Exact fixed Jacobi inverse switch

A fixed scaled Jacobi profile with denominator (x-1)^d, d=0,1,2,
has inverse primitive ratio (d+2)/(1-x) - T_d(x). The exact
endpoint division supplies the anchored lift, and the on-root
Jacobi differential equation proves the ratio without approximation.
T_d has degree at most one, and the reciprocal has nonzero residue.
Consequently the ratio cannot be affine even on three of the fixed
nodes. This excludes all three Jacobi profiles without a residue table.

Endpoints: `fixed_jacobi_anchored_ratio` and
`fixed_jacobi_profile_affine_false`. Direct public imports:
`ERKNativeAnchoredFixedProfilePole`,
`ERK12NativeFixedJacobiEndpointDivision`,
`ERK12NativeAnchoredDerivativeFamily`.

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, direct -j1,
checked in 2.367 seconds with [propext, Classical.choice, Quot.sound].
