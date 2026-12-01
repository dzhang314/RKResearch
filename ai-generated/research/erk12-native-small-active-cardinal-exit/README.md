# Cardinal obstruction for small and partially supported paid flags

`anchored_small_active_cardinal_exit` uses the exact set of nonzero model
weights. If that set is nonempty and has at most `s+1` labels, ordinary
interpolation on it realizes a single literal anchored cardinal input.
Its primitive is nonzero at any missing fixed model root by the earlier
exact characteristic-zero Bezout certificate, whereas the assumed paid
outgoing flag would make that same read zero.

`anchored_linear_partial_support_exit` combines that case (one or two
active labels) with the exact linear derivative flag obstruction (at
least three). A genuinely partly supported paid degree-one flag does
not exist over a characteristic-zero field. A completely empty flag
is not excluded by this source; it needs literal earlier chronology.

Direct public imports: `ERK12NativeAnchoredQuinticModelEquality`,
`ERK12NativeAnchoredScalarSurjection`, `ERK12NativeCardinalDegree`,
`ERK12NativeMissingSupportLinearFlag`, `ERK12NativeFixedCompletionJacobi`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 5.205 s.
Both endpoints use only `propext`, `Classical.choice`, `Quot.sound`.
