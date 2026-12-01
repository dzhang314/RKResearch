# Native fraction-free X-Jacobi cubic projection and exact Bézout

This packet independently checks the two scalar Bézout identities
and the linear reduction of the three normalized evaluated cubic
remainder rows E0,E1,E2. Both guarded deflations are exact universal
CommRing polynomial identities before specializing to a field.
At x≠0, J5(x)≠0, three zero rows force F30=G20=0.
The exact 144-digit nonzero integer Bézout identity rules that out
in characteristic zero. The omitted-root J5≠0 guard follows from
its separate polynomial Bézout, not a real isolation or a sampling.

These are actual kernel-checked `ring` proofs with standard axioms,
not `native_decide`, an assumed compiler receipt, or an unchecked
arithmetic script. No claim about a physical tableau is in the
prototype projection yet: the literal primitive shape and remainder
are proved separately.

Build `ERK12WeightXCubicScalarData.lean`,
`ERK12WeightXCubicProjectionIdentities.lean`, then
`ERK12WeightXCubicBezout.lean`. Pinned Lean 4.36.0 / Mathlib fc4f59e5
single-thread check took 4.80/3.94/2.15 s; prints show only
`propext`, `Classical.choice` where used, and `Quot.sound`.
To verify deterministic source generation, run
`python3 make_lean_scalar.py --out . --check` with the earlier sibling
`erk12-eighteen-minimum-live-two-jacobi-linear-bezout` present.
