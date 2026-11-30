# Strict SDIRK7 A/A: the two third-seed finite lifts are native

This packet joins the
[actual missing-third contacts](../strict-sdirk7-third-seed-rank-contact/README.md)
and their independently verified arithmetic to the original ordinary
`HasOrder 7 A b`. It discharges both actual third-bank nonzero
seed conditions, even when one of the gaps is 1 or 2. Combined with
the previous [second-seed guards](../strict-sdirk7-native-aa-second-seed-guards/README.md)
and [whole-fiber A/A package](../strict-sdirk7-native-aa-complete-fibers/README.md),
the native obstruction now takes **no visibility or seed hypothesis**.

The final contradiction still concerns the all-live eight-stage
A/A chart with two actual nonzero near taps and neither gap equal
to 1 or 2. This is not a native exclusion of all eight-stage
methods. In the remaining exceptional A/A charts both third reads
are proved; the all-live cases with exceptional gaps must still
be rejected separately. No zero-weight or one-tap chart is assumed
closed by these theorems.

## Exact direct-v projection

The two orientations of a missing third read give physical
\(h(u)=0\), \(Q=0\), and either the paid
\(\rho(z,u,v)=0\) or \(h(v)=0\); exceptional spacings cannot
occur on this branch. The smaller Hermite contact is
\(\operatorname{redCubic}=0\) and is now earned.

Four literal ascending cubic coefficient lists in \(v\) are interpreted
as \(5040 Q,\ 4\operatorname{redCubic},\ 2\rho,\ h(v)\).
The true \(3\times3\) cubic Bézout determinant of the first pair is
\[
 48 z^4 F(u,z),
\]
exactly and with fixed integer scale. The proof checks every coefficient
of this identity in the two formal variables; no evaluations are used
to identify the polynomial. The degree-30 table is then transposed by
the already proved coefficient-list identity. The single finite-root
lemma applies to all three true determinants even at specialized cubic
degree drops. Original common diagonal nonzero cancels the \(z^4\)
factor; it makes no assumption about the crossing center.

## Whole mod149 quotient and the exact lift

Normalize the cubic \(h(U)\) in \(\mathbb F_{149}[U]\), and then
normalize the literal degree-30 \(F(U,Z)\) using its checked leading
inverse. The rank-90 algebra is implemented by nested three- and
thirty-coordinate vectors. The executable test checks:

1. the entire \(F\) leader in the cubic \(U\) quotient;
2. both literal cubic Bézout determinant products with their
   stored inverse in the entire \(Z\) quotient.

The arithmetic generator builds the inverse rows by interpolating
the three previously checked exact witnesses. Its negative signs
account for the fixed Bézout-versus-resultant orientation. Nothing
from that interpolation is trusted by the native checker: the true
products are re-evaluated in the full successive quotient. In
particular the repeated \(Z\) factor in the \(U=69\) residue
component is retained with its multiplicity.

The original characteristic-zero \(u,z\) are *not* reduced
modulo 149. The exact stages use monic relations for the scaled
integral roots and keep the physical \(u,z\) as linked fractions.
Their two compatible coefficient bases compose with literal sizes
\(3\) and \(30\). A determinant value in either branch is a
linked fraction whose residue is an actual unit, and so its
characteristic-zero value cannot vanish. No rational integrality
guard on the hypothetical method is introduced.

## Theorem and compiler boundary

- `actual_all_live_AA_third_seed_guards` starts from the actual
  eight-stage order-seven matrix and the all-live A/A taps. It
  takes the two literal finite Booleans as explicit premises,
  and has only `propext`, `Classical.choice`, and `Quot.sound`.
- `actual_all_live_AA_no_order_of_nonexceptional_replays` removes
  all four seed guards in the previous contradiction, with the same
  standard axioms and explicitly supplied finite checks.
- In `SDIRKSevenThirdResidueEndpointCompiled`, the direct third-read
  theorem uses exactly two optional finite compiler leaf axioms:
  `thirdPrimaryCompiled` and `thirdResidueCompiled`. The final
  actual all-live nonexceptional A/A contradiction uses the 34
  predecessor compiler leaves plus just these two. Neither driver
  computes over actual unknown tableau entries.

The field type in the original tableau statements is a
characteristic-zero `Type`, including the reals.

## Reproduction

With Python 3, SymPy and python-flint, from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B ../strict-sdirk7-third-seed-rank-contact/check-third-rank.py \
  .. --verify ../strict-sdirk7-third-seed-rank-contact/third-rank-units.json
python3 -B emit-third-spectral.py .. SDIRKSevenThirdSpectralData.lean --verify
python3 -B emit-third-residue.py ../strict-sdirk7-third-seed-rank-contact/third-rank-units.json \
  SDIRKSevenThirdResidueData.lean --verify
```

The five stock modules
`ThirdSpectralData`, `ThirdSpectralLeaf`, `ThirdResidueData`,
`ThirdResidueProgram`, `ThirdResidueLeaf` (each with prefix
`SDIRKSeven`) were compiled in this order through direct single
threads on Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. Supply
the prior stock package module outputs via `LEAN_PATH`. Both
optional local evaluations completed in less than one second per
module in the pinned release's stock toolchain.

After adding the already built native predecessor modules to
`LEAN_PATH`, compile `ThirdSpectralRead`, `ThirdResidueSound`,
`ThirdResidueLift`, and `ThirdResidueEndpoint` in order; then
optionally `ThirdResidueEndpointCompiled`. The semantic proof
and both original-tableau endpoints passed on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, direct `-j1 -M2200`.
The four-release claim concerns the stock computations, not
Mathlib portability.
