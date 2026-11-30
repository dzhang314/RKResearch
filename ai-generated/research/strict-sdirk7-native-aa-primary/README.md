# Exact generic primary projection for the guarded strict SDIRK7 A/A chart

The exact bivariate primary factor \(F(S,z)\) in the
[written lower proof](../strict-sdirk7-eight-complete/README.md)
is now joined to the original guarded \(\operatorname{HasOrder} 7\)
tableau. This packet proves the *whole* identity
\[
 \det B_{\rm ez}(S,z)=48z^4 F(S,z)
\]
using a small checker of integer coefficients and a
kernel-checked evaluator. It does not sample roots, grid values,
or reduction points. It does not assert the separate secondary
projection \(H(S,z)\) or the generic spectral exclusion.

The two cubic coefficient lists represent \(Q,4P_{\rm bare}\)
exactly as in the
[A/A ingress](../strict-sdirk7-native-aa-ingress/README.md).
The executable checker computes the small Bézout determinant
using nested polynomial coefficient lists, subtracts the exact
\(48z^4F\) table, and checks that **every** integer coefficient
is zero. The primitive \(F\) table has 300 nonzero coefficients
and bidegree \((9,30)\); its independent exact regeneration
compares it to the existing characteristic-zero arithmetic.
There is no degree heuristic in the Lean checker: possible
trailing coefficient zeros are included.

`coeffListMap` proves that Horner evaluation commutes with the
integer casts, addition, negation and convolution. Composing
it twice evaluates the entire bivariate list into an arbitrary
commutative ring. The unused inverse in these operations is
zero, and no inverse occurs in the polynomial computation.
This directly transfers the complete integer coefficient
identity to the arithmetic factor, with no high-memory
expansion of the full determinant in Lean.

- `aa_primary_identity_of_literal_coefficients` proves the
  identity from the single Boolean `primaryCoeffPassed = true`,
  with only standard Lean axioms.
- `actual_guarded_AA_primary_of_literal_coefficients` then
  proves that the actual horizon and the actual sum of both
  arithmetic spacings give \(F(S,z)=0\). It starts from
  `HasOrder 7`, the common lower-triangular nonzero diagonal,
  literal live A taps, all weights live and visible weighted
  seed, nonzero interior border seed reads, and the stated
  spacing exclusions \(1,2\). It assumes no middle pivot,
  cross-bank clock distinctness, positivity, or order of a
  reversed tableau. The cofactor equation is valid even at a
  degree drop in either actual cubic.
- `SDIRKSevenAAPrimaryCoeffCompiled` is the sole optional
  `native_decide` receipt. The optional native corollaries
  `aa_primary_identity` and `actual_AA_primary_horizon`
  introduce exactly that one generated arithmetic axiom.

The [actual four sums](../strict-sdirk7-native-aa-four-sums/README.md)
use independent direct one-variable identities and do not
depend on this generic compiler receipt.

## Replay

```sh
sha256sum -c manifest.sha256
python3 -B generate-primary-coeffs.py .. --verify SDIRKSevenAAPrimaryCoeffData.lean
```
The Python replay needs SymPy, python-flint 0.9, and the
adjacent A/A ingress and its own complete-proof dependencies.

Stock build order: `SDIRKSevenAAPrimaryCoeffData`,
`SDIRKSevenAAPrimaryCoeffProgram`, and optionally
`SDIRKSevenAAPrimaryCoeffCompiled`. It imports the two
stock four-sum table/program modules. Native build order:
`SDIRKSevenAACoeffEval`, `SDIRKSevenAAPrimaryIdentity`,
and optionally `SDIRKSevenAAPrimaryIdentityCompiled`.
Its upstream native import is the four-sum packet's
`SDIRKSevenAAFourProgramFields`.

Verified natively on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Run each module with the prior `LEAN_PATH` objects, for example
`lean -j1 -M2200 --profile -o "$OUT/$m.olean" "$m.lean"`.
The native bridge modules took about \(2.7,2.3,1.6\) wall
seconds, and the optional stock compiler check \(0.22\)
seconds on this pinned toolchain.
