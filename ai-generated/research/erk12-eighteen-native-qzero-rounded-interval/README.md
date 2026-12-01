# Portable exact square evaluator and actual outward interval soundness

The Init-only evaluator computes the two exact determinants for a
specified ordered pair of fixed root indices. It uses fixed-scale
integer bounds, rounding lower products down and upper products up.
The schematic relational interpreter proof transfers every operation
to the *same* exact real calculation. Fine integer brackets and their
ordering are checked separately. These files do not assert that all
40 specified determinant computations pass; that receipt bank is
separate. They also do not assume that any actual tableau coefficient
is rational or that the real roots occur in physical numeric order.

Portable dependency order (verified on 4.34.1, 4.35.0, 4.36.0 and
4.37.0-rc1, one direct thread, no Mathlib): SquareArithmetic, followed
by SquareEvalTransfer and FineBoxChecks (independent of one another).
The transfer and exact integer-box theorem axioms are standard-only.

Then check ERK12QZeroRoundedRealSound on pinned Lean 4.36.0 and
Mathlib fc4f59e with the cached public
ERK12WidthEighteenGaussIntervalSound exact corner bounds.
This file proves the Euclidean floor/ceiling arithmetic in the reals
and that an exact checkPair Boolean receipt yields both nonzero real
rank determinants on the corresponding boxes. Both theorem axiom
reports standard-only. Worker one direct thread, 2.13 seconds.
