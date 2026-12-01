# Exact two-event scalar profile at rank two

On five true roots of the univariate Lobatto quintic, a fully
supported scalar P1 head advance gives either the literal shift at
0 with a monomial weight, or the shift at 1 with one of three
Jacobi weights. This uses the earlier symbolic top-coefficient
split with P1, not root isolation or numerical sign testing.

For the next distinct one-line event, the zero-shift monomial has
an affine primitive ratio whose root is again 0. For the unit-shift
nonzero-top branch the quotient weight is an endpoint power;
the factor `(1-X)^2` excludes powers zero and one. The three
remaining powers are checked by their exact anchored primitive
reads. The only different new shift is `7/12`, and then the
original full weight is a nonzero multiple of `X² D'`.
The theorem does not preassign a second event to a foreign clock.

Compile `ERK12NativeRankTwoFirstTwoProfile.lean` after
`ERK12NativeRankTwoProfileReads` and the public native
`ZeroReadSmallFlagProfile`, `NonzeroReadSmallFlagProfile`,
and `AnchoredQuinticModelEquality` modules. It is generic over
characteristic-zero fields and pinned Lean 4.36 reports only
standard axioms.
