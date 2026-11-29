# Exact native scalar gates for the real cubic first-polar chronology

This standalone Lean source reconstructs and strengthens the
algebra of the [first-polar mathematical obstruction](../dirk13-real-nonc2-third-polar-entrance/README.md).
It checks the fourth and fifth gates and the exceptional
[golden sixth gate](../dirk13-real-nonc2-third-polar-golden/README.md)
without solving for any early matrix tap.

Write `x,t` for the first two proper clocks, `u` for the
first polar clock, `s=x+t` and `m=xt`. Define
`D=s²-6m`, `E=s²-5m`, `T=5s²-24m`, `R=s²-3m`.

* The exact fourth gate is a square, with new-clock factor
  `D Y+ms`. Its denominator is explicit; no sign assumption
  on it is needed for the root implication.
* In the golden case `E=0` the two earlier linear equations
  cannot select the fourth head, but the physical primitive
  quadratic remains a nonzero multiple of a square.
* The homogeneous fifth determinant, once its two cubic
  corrections are measured, is reduced to a polynomial in
  just `s,m,Y`. Its nontrivial factor is
  `(Y²-sY+m)(D Y+ms)³`. Two short pseudo-remainders give the
  separate generic return-to-polar contradiction:
  simultaneous vanishing of the scalar and mixed numerators
  at `u` forces `u=y`, the fourth clock. This is
  `generic_polar_return_forces_fourth`; its nonzero assumptions
  are explicit and no resultant solver is trusted.
* At golden, the next mixed test with two active polar clocks
  has the exact sixth square. Its factor can rule out new
  clocks once the associated signed null features are paid.

These are fully checked real identities. The assertion that an
arbitrary literal lower tableau actually supplies the stated
interpolated coefficients, and the complete non-C(2) or lower
theorem, are **not** part of this packet.

For replay, use the pinned Mathlib environment above and
`lean -j1 D13CubicScalarAlgebra.lean`. No earlier research
modules are imported. See [native-replay.txt](native-replay.txt).
