# Two compatible physical features at their first possible loss

If literal scalar and head features were both in the earlier original
block restriction of the core, one appended physical row cannot make
them jointly independent modulo the core. The actual two old witnesses
can be combined using their discrepancy on that one row. This gives a
nonzero pair of coefficients still agreeing with the core. If the head
has become loud, any such pair normalizes to a scalar/head tie. Its
slope is allowed to be zero, subject to later actual transversality.

Endpoints: `blockMatch_nontrivial_pair_after_first_step` and
`blockMatch_normalized_tie_from_loud_head`. Direct public import:
`ERKNativeClockBlockLinearReads`. Lean 4.36.0 (611c117b), Mathlib
fc4f59e5, direct `-j1` check 1.719 s. Standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`.
