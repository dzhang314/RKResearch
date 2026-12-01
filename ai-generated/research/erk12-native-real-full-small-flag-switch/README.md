# Exact real full-support P2 then P1 switch obstruction

For an actual anchored scalar derivative family, zero top reads
allow only shift zero and a monomial input weight. A nonzero top
read allows only shift one and a Jacobi derivative profile. At the
same two consecutive fixed roots, the first profile's product is
strictly positive and the other profile's product is strictly
negative. Multiplication by either first-step clock factor cannot
change this sign because both model roots lie strictly between 0
and 1. Thus no distinct consecutive full-support P2 and P1 steps
exist. Either original shift may be zero or one; no chronology
or tableau assumption is used in this scalar read adapter.

Endpoints: `real_fixed_full_support_small_flag_pair` and
`real_fixed_full_small_flag_switch_false`. Direct public imports:
`ERK12NativeZeroReadSmallFlagProfile`,
`ERK12NativeNonzeroReadSmallFlagProfile`,
`ERK12NativeRealFixedAdjacentSigns`. Lean 4.36.0 with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, -j1 direct, checked
in 2.297 seconds with just [propext, Classical.choice, Quot.sound].
