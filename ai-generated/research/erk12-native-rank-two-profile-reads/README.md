# Three exact rank-two Jacobi primitive reads

On every root of the original degree-five Lobatto polynomial,
write `U = X^2 D'` with monic `D`. The three normalized
one-line inputs after a shift at 1 are
`(X-1) U`, `U`, and `U/(X-1)`. Their true degree-five
anchored interpolants have primitive / input ratios
`(7-12 X)/60`, `(1-X)/6`, and `(1-X)/2`.
The last input and last primitive read have the denominator
cleared by the same `X-1`; no root division occurs here.

The characteristic-zero scalar identities are all exact
polynomial multiples of the integer-scaled degree-five D
(the last primitive equality is a polynomial identity).
No compiler-based or real approximation receipt is used.
The file does not infer that any actual tableau has these
profiles or that these events exhaust its chronology.

Compile `ERK12NativeRankTwoProfileReads.lean` after
`ERK12NativeAnchoredScalarAdvance` and
`ERK12NativeFixedCompletionJacobi` with pinned Lean 4.36.
The main result reports only the three standard axioms.
