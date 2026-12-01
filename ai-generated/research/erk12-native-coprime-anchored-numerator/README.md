# Original anchored numerator interpolation and surviving model weights

For an anchored `f = X F`, use a single normalized numerator
`Q F + D p`, where `D` is the original quintic with leading coefficient
132. If `Q(0) = 0`, this is also `(Q/X) f + D p`. No generic
normalization by a global leading coefficient of `Q` is needed.

When `degree(Q) <= r`, `r >= 1`, and `Q` is nonzero at five distinct
model roots of `D`, the numerator map from `degree(F) <= 4`,
`degree(p) < r` is onto all polynomials of degree at most `r+4`.
Interpolate `F` at those true model roots and divide by the fixed monic
quintic. At each model root the physical read is
`f(x) = (x/Q(x)) * num(x)`. The source also gives the needed factor
`primitive(X F) = X G` with `degree(G) <= 5`, and proves that the weight
`(x/Q(x)) * product_{z in B}(x-z)` is nonzero exactly when such a
nonzero model root is outside the event set `B`. These are field
algebra statements; actual event chronology is a separate adapter.

Direct public imports: `ERK12NativeFixedCompletionJacobi`,
`ERK12NativeFourModelAnchoredLift`, `ERK12NativeAnchoredGridPrimitive`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 2.053 s.
Each of the three receipt endpoints prints only `propext`,
`Classical.choice`, `Quot.sound`.
