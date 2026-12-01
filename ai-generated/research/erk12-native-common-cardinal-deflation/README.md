# Exact anchored common-clock cardinal and bounded head companion

At a true fixed root g, the already kernel-checked literal cardinal C_g
satisfies
`(X-g) C_g = 132^3 X D`.
The factor 132 cubed is positive in the real application and is tracked
exactly by coefficient expansion, not by proportionality. At a true
common root, factor the head polynomial Q by `X-g` and choose the
signed companion p so that `(X-g) p = -132^3 Q`. If `degree(Q) <= r`,
the companion has degree strictly below r; the identically zero
companion is also allowed. These two equations do not divide any realised
read by Q or by its derivative. Actual block masking and chronology are
separate dependent sources.

Direct public imports: `ERK12NativeCoprimeAnchoredNumerator`,
`ERK12NativeCardinalDegree`, `Mathlib.Algebra.Polynomial.Roots`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.789 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
