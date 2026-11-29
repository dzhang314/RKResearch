# Kernel-checked exact real ordinary DIRK13 with eighteen stages

The unconditional Lean theorem
`RKResearch.Certified.Graded.DIRK13Tail.real_dirk13_exact_eighteen`
returns a literal real (18	imes18) coefficient matrix and real
eighteen-component output row. It proves that the matrix is lower
triangular, the ordinary Runge–Kutta order is at least 13, and **the
same tableau fails order 14**:

```lean
∃ (A : Matrix (Fin 18) (Fin 18) ℝ) (b : Fin 18 → ℝ),
  A.IsLowerTriangular ∧ HasOrder 13 A b ∧ ¬ HasOrder 14 A b
```

This is the actual construction in the
[exact mathematical width-eighteen witness](../dirk13-eighteen-repeated-pair-real/README.md).
The prior [restored ten-row block](../dirk13-eighteen-native-restored-new-block/README.md)
uses the same selected exact real root and split cardinal weights. This
last packet adds the checked actual old bank and the chronological join.

* The old bank is the literal eight-row polynomial-quotient array with
  normalized clocks (0,1/4,1/2,3/4,1,1,-1,ho), where
  (ho=b/a). The seven actual denominator factors are checked,
  not assumed. The device checks its five scalar powers, two marked
  actions, six decoder powers, three decoder modes and all 48 copied
  evaluation/primitive coordinates. The source generator reads the
  existing [exact old bank](../dirk13-two-free-copy-eight-bank/README.md)
  and provides the seven factored denominator shapes; Lean checks the
  exact identities independently of the generator.
* The old root induction shows, for every genuine normalized tree
  of size (mle6), a deviation (d,p(c)) of degree at most
  (m-4), absent below size four. The two marked actions suffice:
  multiplication of two marked factors would first reach size seven.
  The decoder sends these deviations to a scalar multiple of the
  derivative of the square of the three-copy hull. No truncated or
  numerical tree enumeration is a premise.
* Scale the old matrix by (a), with the decoder composed with
  (Xmapsto X/a). Its three copies are exactly (0,a,b).
  Constant decoding and the old row sums make the folded clocks the
  actual matrix row sums. The old/new graded fold applies to the
  restored ten-row block and gives ordinary rooted order 13.
  The strictly negative normalized next bush comes from the
  checked full signed scalar weight regrouping. The eighteen indices
  are then relabeled in forward chronological order, reversing the
  new ten without changing the ordinary rooted weights.

The Lean certificate here is the exact-order **upper** endpoint.
The separate [real lower-bound proof](../dirk13-real-eighteen-lower/README.md)
is not restated as an unconditional native lower theorem by this packet.

## Replay

Use pinned Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Put the checked root,
density, guard, reverse and repo `RKCert` OLeans on `LEAN_PATH`.
Use the directory containing `D13RestoreLiteral.olean` as the
restored-block cache. From this directory:

```sh
python3 -B build.py /tmp/dirk13-exact-build --lean /path/to/lean \
  --restored-cache /path/to/checked/restored --compare-generated
```

The optional flag rebuilds and byte-compares all twelve generated
old-bank sources. The sections are split so their rational-expression
normalizations replay without one oversized native source. The final
theorem has only the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

### Ordered replay from the scalar rule

To rebuild all physical intermediate packets rather than take a
restored-block cache, place the checked repository
`RKCert.ReviewedNative.DIRK13HermiteLow`,
`RKCert.ReviewedNative.DIRK13HermiteReversePrefix` and
`RKCert.ReviewedNative.GradedPrefix` dependency OLeans and the
pinned Mathlib paths on `LEAN_PATH`. Pass the checked scalar-rule
dependency directory (containing `D13DensitySites.olean`,
`D13SelectedRoot.olean`, and their dependencies):

```sh
python3 -B replay_from_scalar.py /tmp/dirk13-physical-through-exact \
  --lean /path/to/lean --scalar-cache /path/to/checked/scalar \
  --compare-generated
```

This serial sequence is physical guards → selected exterior tail
reads → all ninety normalized reads → signed transpose → restored
new block → actual old bank and chronological `Fin 18` endpoint.
The `--compare-generated` flag also compares the reproducible
sources in the intermediate tail and transpose packets.
