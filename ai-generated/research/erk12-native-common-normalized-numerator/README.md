# Exact shared-deflated numerator and freely assignable common reads

Write the genuinely anchored scalar input as `f = X F`; use
`N = q F + D0 p` after deflating the literal common factor T from D
and Q. Then `Q f + X D p = T X N` as cleared evaluations. This
identity is independent of whether Q has an origin factor.

With (t = |J|), interpolation is onto every numerator of degree
at most (r+4-t), simultaneously with arbitrary scalar reads on
the genuine common set J, if (deg q+tle r), (deg Fle4),
and (deg p<r). The proof chooses F at all five distinct model
roots, dividing only by the nonzero x on J and by q at noncommon
model roots. It then exactly divides the remaining polynomial by
the noncommon factor and restores the fixed scale. The (t=5)
case is included. No assertion is made that these virtual free
reads survive the actual physical prefix; literal detected ties
and completions are separate.

Direct public import: `ERK12NativeCommonClockDeflation`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 7.322 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
