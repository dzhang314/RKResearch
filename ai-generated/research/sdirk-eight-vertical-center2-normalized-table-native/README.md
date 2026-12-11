# Lean checks for the twelve normalized coefficients at vertical center 2

At U=559 and V=2, over characteristic 1031, the twelve entries of the actual normalized column table are polynomials of degree at most ten in g. Lean checks the shared degree bound, the twelve candidate polynomials at eleven distinct points, and the interpolation identity. Ring-homomorphism transport gives the same identity in any target with a specified map from the residue field, including coefficient models with nilpotents.

Separately, a coefficientwise Bézout check certifies that the recorded univariate polynomial is invertible at any root of the recorded degree-27 modulus. This does not yet identify that polynomial with the actual incidence minor or prove that the physical complementary factor gives a root of the modulus. Neither this check nor the interpolation alone excludes the vertical chart.

Lean 4.36.0 checked the declarations, with only standard axioms in the audits. From the `ai-generated/lean` package:

```sh
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableInterpolationAudit
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RecordedBezoutAudit
```
