# Actual free-axis inverse and affine Cauchy multiplier

The paid inverse of the literal remaining free-axis target
is the derivative of the doubly anchored quartic lift,
normalized by gamma^2*T(gamma) where T is the true omitted
quintic factor. Its read on each of the four other model
labels is the actual Cauchy derivative. If those reads
fit the pre-existing tied affine head, they force
R=(X-gamma)L to multiply its scalar weight to X^2*D'.
The affine L cannot vanish at any of the four labels.
All true root and degree guards are explicit.

Endpoint: paid_free_axis_forces_affine_cauchy_multiplier.
Direct public imports: ERK12NativeOneFreeLinearJacobiRead,
ERK12NativeFourModelAnchoredLift, ERK12NativeAnchoredDerivativeFamily.
Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
direct -j1 check took 2.351 seconds and printed
[propext, Classical.choice, Quot.sound].
