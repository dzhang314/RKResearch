# Kernel-checked real physical fold

The two modules here bind the native order proof to actual real matrices,
their stage sums, actual physical weights, and the degree-five decoder.
They build on [the graded fold](NATIVE-FOLD.md) and [the scalar
ingress](NATIVE-INGRESS.md).

* [`DIRK13HermitePhysical.lean`](../../lean/RKCert/ReviewedNative/DIRK13HermitePhysical.lean)
  puts the old and new arrays in the actual index sum. Its `Physical`
  certificate supplies the old action, physical folded new action,
  the three decoder copy evaluations and primitive evaluations,
  zero weight off the three copied old indices, the true G/H moment
  and transpose read certificates, and order-13 quadrature. From these
  theorems derive the exact clock, matrix and product excess laws and
  the actual full weighted reflection through degree five.
* [`DIRK13HermiteLow.lean`](../../lean/RKCert/ReviewedNative/DIRK13HermiteLow.lean)
  derives actual pure normalized profiles through size seven on
  every new stage and the three old copied stages. Its only extra
  premises are one `sigma` restoration, its primitive vanishing at
  the copies, and the degree≤5 decoder's old normalized trace through
  tree size six. This is the low old-bank profile identity, not a
  low weighted-order premise. The result `Physical.realFoldOrder`
  establishes genuine `HasOrder 13 A b` with no higher tree, forest,
  or output premises. The separate theorem `Physical.realFoldExact`
  adds the explicit scalar failure of the order-14 bush.

The real algebraic tableau in the main mathematical proof is
independent of this module. In particular this does not yet assert
that a Lean literal 18-stage datum instantiates the listed copy,
read, scalar moment, and bad bush premises. The latter is a single
scalar premise, not an order-14 tree certificate.

The matching Lean 4.36.0 / Mathlib v4.36.0 replay is recorded in
`native-physical-replay.txt`. Compile the two linked modules in the
order shown (after the native fold and ingress modules), using
`lean -o ...` with the same RKCert and Mathlib paths.
