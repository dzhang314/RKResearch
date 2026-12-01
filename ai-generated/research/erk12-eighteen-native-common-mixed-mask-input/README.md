# Realize an exact bounded deflated input on all original masks

`actual_common_mixed_mask_realize_anchored_input` starts with an
actual anchored quintic, a bounded shared-deflated input numerator,
and the exact calibrated nonfree model conditions at one literal
prefix. Common algebra interpolates its scalar read at each actual
shared node, leaving genuinely free values as specified. The five
nonzero model reads plus true origin identify the original scalar
polynomial, and the selected head has degree strictly less than r.
The full actual mixed block matches then follow from the checked iff.

The conclusion is independent of stage-rank gain or a judgment
about the future chronology. It does not assume ordinary order
of a projection.

Direct public imports: `ERK12WidthEighteenCommonMixedMaskIff`,
`ERK12NativeAnchoredQuinticModelEquality`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.340 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
