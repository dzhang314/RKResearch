# ERK12 arbitrary-shift zero-top profile

On five distinct nonzero nodes of a monic quintic, assume an actual
anchored derivative family of degree s=1 or 2, nonzero scalar input
weight at each node, and zero top read for every monomial of degree
below s. The shift is zero and the scalar input weight on those nodes
is a nonzero multiple of one monomial X^j, with 1 <= j <= 4.

The commutator's zero top term gives a constant derivative ratio.
Interpolation on all five nodes clears denominators and gives a
polynomial identity. Its lowest coefficient excludes a nonzero shift.
The resulting shifted Euler equation yields a single shifted power.
The shift is not assumed to be a model root. This excludes no full
ERK chart on its own.

Endpoint: `zero_read_small_scalar_flag_profile`. Direct public imports,
in dependency order, are `ERK12NativeCompletionZeroRead` and
`ERKNativeShiftedEulerMonomial`. The pinned single-thread check
(Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
took 2.335 seconds and printed just
[propext, Classical.choice, Quot.sound].
