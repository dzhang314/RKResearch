# Strict SDIRK7 A/A: native whole-cubic receipt program

This packet binds one type of finite receipt from the
[scaled Z/W tower](../strict-sdirk7-native-aa-zw-tower/README.md).
It verifies that an executable arithmetic program evaluates the **literal**
fourfold bare polynomial plus the chosen physical pencil norm. It then
checks the complete width-three quotient, not scalar evaluation at
selected roots of the cubic.

## Standard-only semantic bridge

- `jointNormTape_read` interprets the ring program as the actual
  \(4P_{\mathrm{bare}}+N\) in any commutative coefficient ring. It computes
  only the two Legendre columns and the three chosen literal rows,
  and implements the same full two-slot algebra \(U^2=SU-W\). No
  division, orientation selection or separability is used.
- `normalizedRead` turns a normal-vector program with a checked
  leading inverse into a sound arithmetic program on a monic polynomial
  quotient of arbitrary fixed positive degree. Its lower relation is the
  ordinary negative normalized lower coefficients. The proof evaluates
  the literal polynomial at the quotient root and uses the checked top
  coefficient, with no hypothesis that the coefficient ring is a field.
  This is reusable for the degree-30 and width-three finite replays.
- `cubicKUnit_sound` interprets a Boolean lead-and-inverse check as a
  unit in the entire literal cubic quotient. Padded normal form equality
  is preserved by the two consecutive polynomial reads. The underlying
  S and Z values are the actual frozen spectral factor root and its
  stored F/H selector.
- `cubicKUnit_for_local` identifies the checked cubic with exactly the
  cubic in the dependent local Z/W receipt once the **whole-F** Q
  leader inverse is supplied. Its image is the same specialized
  inverse by a proved uniqueness identity. A nonzero leader only
  at the common Z is not substituted for the larger hypothesis.

All these lemmas have only `propext`, `Classical.choice`, and
`Quot.sound` (or a subset); their finite Boolean and whole-F arguments
are explicit.

## Optional compiler calibration, exactly two factors

The independently verified witness fixture already binds all seventeen
cubic inverses in exact FLINT. Here stock Lean executes the arithmetic
for the two literal **degree-one S factors** (entries 0 and 1).
The compact fixtures are derived from the original witness by evaluating
the stored whole-F Q-leader inverse at its stored Z selector. Each
width-three inverse is taken unmodified. The optional
`cubicWitness0_unit` and `cubicWitness1_unit` each use exactly its
single isolated compiler leaf. No other native cubic receipts or
whole-F H Bézout and Q-leading receipts are asserted.

These two stock proofs compile in about 14–20 seconds combined on the
four tested releases. The current straight program recomputes affine
entries and uses unaccelerated coefficient convolutions; no
degree-1012 run is undertaken. The full remaining native join should
share the six affine entries and replace expensive wide leaf arithmetic
with segmented exact convolution or a checked remainder product.
No unconditional native stage bound follows from these two calibrations.

## Replay

With Python 3 and python-flint, from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B emit-cubic-sample.py \
  ../strict-sdirk7-native-aa-mod101-normalization/SDIRKSevenAASpectral101Data.lean \
  ../strict-sdirk7-native-aa-zw-tower/aa-zw-certificate.json \
  --verify SDIRKSevenAACubicResidueData.lean
```

Compile in dependency order via direct `lean -j1 -o ...`:

1. Stock: `SDIRKSevenAACubicNormProgram`, `SDIRKSevenNormalizedVector`,
   `SDIRKSevenAACubicResidueData`, `SDIRKSevenAACubicResidueProgram`,
   optional `SDIRKSevenAACubicResidueCompiled`.
2. Mathlib: `SDIRKSevenAACubicNormProgramSound`,
   `SDIRKSevenNormalizedVectorSound`, `SDIRKSevenAACubicResidueSound`,
   optional `SDIRKSevenAACubicResidueLiftCompiled`.

These use the previous Z/W tower, cleared norm, and bare polynomial
programs. All five stock modules passed on 4.34.1, 4.35.0, 4.36.0 and
4.37.0-rc1. Native modules passed on pinned Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
