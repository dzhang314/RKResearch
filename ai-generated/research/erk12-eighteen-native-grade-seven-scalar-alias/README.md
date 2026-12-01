# Exact scalar aliases at the original sharp grade seven

For a strictly lower-triangular original `Fin 18` tableau with
ordinary `HasOrder 12` and `WidthPureRank A 6 = 7`, the two scalar
polynomials `(X-1) X D` and `J(X D)` have genuine grade-seven
pure columns. Here `D` is the original integer-scaled degree-five
Lobatto polynomial and `J` is the primitive based at zero. Applying
the original clock minus identity, respectively the original strict
matrix, kills the physical normalized terminal indicator. No
analogous assertion is made for an arbitrary equal-clock peer.

Every degree-at-most-seven polynomial whose original evaluation is
grade-seven pure is a linear combination of these two. Physical
origin sets the constant to zero; the aliases have independent
first/second coefficient jets. After subtracting those jets, the
five paid moments (grades 0 through 4, highest payment
`4 + 7 + 1 = 12`) give the exact shifted 5-by-5 Cauchy system
with entries `1/(i+j+4)`. Its whole kernel is zero. Characteristic
zero is explicit; there is no real-isolation or compiler arithmetic
dependency in this proof.

Compile `ERK12WidthEighteenGradeSevenScalarAlias.lean` after public
`ERK12WidthEighteenDelayedModelSpill` and
`ERK12NativeCoprimeAnchoredNumerator`. Checked by direct Lean
4.36.0 with pinned Mathlib. Both public theorems report only
`propext`, `Classical.choice`, `Quot.sound`.
