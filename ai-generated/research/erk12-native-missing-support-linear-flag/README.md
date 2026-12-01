# Exact missing-support linear derivative flag

`missing_support_linear_scalar_flag_false` excludes a true paid linear
derivative family on five simple nonzero model roots when three distinct model
values are active but at least one model value is missing. The commutator at
the missing model row fixes the top correction; the three active evaluations
then fix a constant derivative multiplier. The resulting anchored Euler
polynomial cannot have the given nonzero missing root. The proof is
characteristic zero and does not require ordered-field signs.

The result assumes the actual derivative-family interface and its anchored
model hypotheses. It proves neither a physical support count nor a
chronological guarantee that a particular step has linear input degree.

Direct public imports: `ERK12NativeCompletionZeroRead`,
`ERKNativeShiftedEulerMonomial`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 2.481 s.
The endpoint prints only `propext`, `Classical.choice`, `Quot.sound`.
