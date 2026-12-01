# Exact shared fixed-clock factor and independent numeric-origin degree

Let M be the five original simple interior fixed roots, and J the literal
filter of M where Q vanishes. The original D is factored as the monic
factor product over J times `D0 = 132 * product(M \ J)`. In particular
D0 is nonzero at each true common root, irrespective of any higher
multiplicity of a root in Q. The head has the exact factorization
`Q = product(J) * q`; it is not assumed that q is nonzero at J.
It is nonzero at the noncommon fixed model roots.

When zero is not in M, the factor product over J is nonzero at zero.
Thus `q(0)=0` iff `Q(0)=0`, and an origin factor costs one additional
degree beyond `card J`. This invariant is not inferred from an event
count; the actual measured origin detector is a separate module.
The degree bound is unrelated to the positive scale 132 cubed in the
later particular cardinal normalization.

Direct public imports: `ERK12NativeCoprimeAnchoredNumerator`,
`ERKNativeFiniteClockFactors`. Lean 4.36.0 (611c117b), Mathlib fc4f59e5,
direct `-j1` check 3.365 s. Standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`.
