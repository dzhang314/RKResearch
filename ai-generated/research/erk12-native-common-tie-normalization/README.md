# Exact normalized nonzero coefficient for a transverse common tie

After deflating D and Q by the true common factor T, the localized
cardinal and its head companion satisfy `q f + X D0 p = 0` as
polynomials, including at the common root itself. Cancellation is
done before evaluation; there is no division by the zero value of T.

The physical tie `1 - z*w` requires `z*f+p=0` for a matching
two-feature pair. For `f = X F` and `N = qF + D0 p`, the nonzero
pivot is `q(a) - a*D0(a)*z`. If that pivot vanished, the localized
cardinal would pass the line by the cleared identity, contradicting
the actual transverse cardinal test. Thus the allowed scalar read
is exactly `[a/(q(a)-a*D0(a)*z)] * N(a)`. No condition that q(a)
itself be nonzero is made. The conditional local lemma is
characteristic zero and does not count actual physical capacities.

Direct public imports: `ERK12NativeCommonCardinalDeflation`,
`ERK12NativeCommonNormalizedNumerator`,
`ERKNativeClockBlockLinearReads`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.354 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
