# Exact 55-place real Lobatto root coverage

Each fine integer endpoint is interpreted via exact scaling of the
actual fixed D polynomial, and each strict bracket/stage-independent
clock ordering is transferred to the reals. There are five distinct
real roots in the tight boxes. All other real roots are excluded by
an explicit injective comparison with the separately certified
five-root model. No original physical stage ordering is assumed.

Check ERK12QZeroFineRealBoxes on pinned Lean 4.36.0, Mathlib fc4f59e,
one thread, after exact ERK12QZeroRoundedRealSound, portable
ERK12QZeroFineBoxChecks, and published
ERK12WidthEighteenLobattoRealRootBoxes. Cached original private imports
Real.Sqrt and Topology.Order.IntermediateValue are used explicitly.
Worker 4.21 seconds, standard axioms only. This does not assert that
any particular determinant lies away from zero.
