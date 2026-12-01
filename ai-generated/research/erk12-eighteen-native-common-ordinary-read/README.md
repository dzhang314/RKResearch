# Deflated ordinary numerator tests at original noncommon clocks

`actual_deflated_normalized_numerator_ordinary_read` proves the original
block-match iff at a numeric clock outside the actual common set J.
The fixed common factor T is canceled only there, not at any shared
root. A foreign Q-pole still tests the head and not the scalar. The
separate physical zero-clock test is retained; at a real Q-origin pole
it can detect its head, and otherwise the zero feature clears.
No coprime assumption elsewhere on the original tableau is made.

Direct public imports: `ERK12WidthEighteenNonzeroQLocalRead`,
`ERK12NativeCommonNormalizedNumerator`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.878 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
