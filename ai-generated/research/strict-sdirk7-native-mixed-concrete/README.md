# Strict SDIRK7: concrete finite certificate for both all-distinct mixed charts

This is an exact, characteristic-zero closure of the finite gap in
[the actual anchored mixed chart](../strict-sdirk7-native-mixed-anchor-join/README.md).
The two end theorems start from the original eight-stage `HasOrder 7 A b`, lower
triangularity, one shared nonzero diagonal, the visible weighted seed, and
the actual Z/A or A/Z taps. They rule out their chart if all eight physical
clocks are distinct. No assumption of ordinary order for the reversed
tableau is used. The necessary clock collisions at arithmetic strides one
and two are dispatched by the original-tableau spacing aliases; the
theorems `no_actual_distinct_ZA_of_literal_replay` and its A/Z
counterpart need no stride exclusion. **Repeated-clock cases, the A/A phase, and the unrestricted
width-eight proof are not certified by this packet.**

## Integer quotient and exact denominators

Write (F_{30}(z)=sum_{i=0}^{30}c_i z^i), with (c_{30}=11).
Use the degree-thirty **monic integral** relation
[
  widehat F(Y)=Y^{30}+sum_{i=0}^{29}c_i,11^{29-i}Y^i,qquad
  widehat F(11z)=11^{29}F_{30}(z).
]
The native equality checks all coefficients against the actual spectral
projection. For any candidate horizon (z) over a characteristic-zero
field, the exact evaluation sends the quotient root (Y) to (11z).
A separate map sends integral coefficients to (mathbb Z/13), and the
quotient root to the residue quotient root. Monicity gives the same
power basis in both algebras. This lets a checked residue unit lift to
an exact nonzero value at **every** exact root, without either reducing
(z) or embedding its field into a residue field. The target field
need not be ordered, and no irreducibility of either quotient is assumed.

The finite program starts by dividing (Y) by the integer 11. Its other
constant denominator instructions are the integer moment and factorial
normalizations (2, 3, through 7 as needed, 720, and 5040); all are checked
units modulo 13. The nonconstant denominator instructions include the
true spacing minor, the center denominator (T), the arithmetic tap
normalizers, the rear Lagrange differences and the seam coefficient
(alpha). Each individual inverse instruction is accepted only if its
product is one in the entire residue algebra. The exact joint-fraction
invariant earns nonvanishing of that *same* denominator before it lifts
the inverse, and the three output inverse checks then earn
(T
e0, alpha
e0, det
e0). There is no rationality, integral
denominator, or good-reduction assumption on a tableau coefficient,
stage clock, spacing, seam value, or other unknown. The integer constants
and their denominators describe the certificate itself.

The three final values are those of `anchorGateValues`, not auxiliary
resultants. In particular, the degree-five/six anchor moments and the
degree-six shifted cardinal offsets are tied to the erased products of
the true fixed physical sites, and the program uses the actual fourth
affine read from the prior native chart. There are no hypothetical
nodes at roots of the formal anchor polynomial.

## Replay

Run from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B generate-receipt.py .. --verify SDIRKSevenConcreteMixedData.lean
```

The Python implementation reconstructs the literal coefficient data
from the adjacent degree-30 packet, uses independent SymPy polynomial
multiplication and Bézout inversion, checks both primes 13 and 23, and
compares the generated Lean fixture byte for byte. At 13 the residue
factor degrees are (6,12,12); at 23 the factor degree is (30).
The independent implementations agree on all three displayed degree-29
vectors at 13. There are 18 distinct inverse records at 13. Both the
inverse input normalization and the finite arithmetic are additionally
bound to exact field operations in the Lean proof.

Lean module roles:

* `SDIRKSevenResidueCompute`: executable bounded coefficient, addition,
  monic shift, multiplication, inverse checking, and anchored program.
* `SDIRKSevenConcreteMixedData`: literal integer and inverse fixture.
* `SDIRKSevenProgramMorphism`: structural projections of that same
  arithmetic program into the exact field and the finite evaluator.
* `SDIRKSevenResidueSound`: every accepted coefficient operation and
  inverse maintains an exact joint fraction in a generic ring/field
  interpretation. Its proof is independent of the concrete numerical
  receipt.
* `SDIRKSevenMonicQuotient`: generic monic power basis and compatible unit
  lift, using the cached small polynomial/ideal dependency closure.
* `SDIRKSevenConcreteMixedQuotient`: the specific monic polynomial,
  residue interpretation, true exact root, and three proven nonzero
  arithmetic outputs from a Boolean receipt.
* `SDIRKSevenConcreteAnchorSemantics`: exact spacing and center binds,
  finite moment/cardinal-to-native anchor bindings, and final
  `gateProgram_field`.
* `SDIRKSevenActualMixedAllDistinct`: the two actual-chart exclusions
  from the single literal Boolean receipt, including the explicit
  stride-one/two aliases. It has only the usual `propext`,
  `Classical.choice`, and `Quot.sound` axioms and does not import the
  companion compiler leaf.
* `SDIRKSevenConcreteMixedCompiled` uses `native_decide` only to compute
  `allPassed = true`. `SDIRKSevenActualMixedCompiledEndpoint`
  supplies that one result to both original-tableau proofs. Their
  exact extra compiler axiom is reported by `#print axioms`. This
  optional endpoint is fully closed modulo that one compiler check;
  it is not an axiom-free kernel-only computation.

For direct Lean compilation, prepend an output directory to `LEAN_PATH`
and compile these source modules into it with `lean -j1 -o "$OUT/$m.olean"
"$m.lean"`. Build the stock core, literal data, stock program morphism
and chosen receipt first. In the Mathlib group use monic quotient,
residue soundness, concrete quotient, anchor semantics, actual
mixed chart, and optionally the compiled endpoint. Prior research imports are
`FiniteFreeResidueLift`, `SDIRKSevenFiniteFractionBridge`,
`SDIRKSevenSpectralGateTapes`, `SDIRKSevenMixedMinorGuard`,
`SDIRKSevenMixedProjection` and `SDIRKSevenMixedSpacingContacts`.
The Mathlib check is specifically Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with the repository's
matching upstream module objects; the Mathlib proof is not claimed
portable to other releases.
