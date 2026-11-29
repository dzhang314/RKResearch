# Kernel-checked real DIRK11 minimum and exact-width classification

DIRK11RealMinimum.lean joins the unconditional literal real tableau to
the existing uniform rooted lower bound through ReviewedOrderBridge.
No stage-order, sign, nonzero-diagonal, or distinct-clock assumption
is added to the lower bound.

* dirk_order_eleven_real_stage_floor: every real lower-triangular
  order-11 tableau has at least 13 stages.
* dirk_order_eleven_real_stage_minimum: 13 is the least such width.
* dirk_order_eleven_real_exact_width_iff: exact order 11, including
  failure of order 12, is possible at width s exactly if 13 ≤ s.
  The forward direction is the same floor; the reverse direction
  appends zero rows, columns and weights to the real literal
  13-stage witness and preserves all elementary weights.

Checked on Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
Mathlib 4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842), after
compiling UniformDIRK, ReviewedOrderBridge, StagePadding, and the
unconditional real literal endpoint. The olean import paths need
both the reviewed root project and ai-generated/lean sources.
