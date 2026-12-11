# Lean reduction of the physical center-2 branch to a cubic

In the source-only clean opening of the depth-nine ten-stage chart, assume the original tableau has order eight, is lower triangular with a common nonzero diagonal, and satisfies the stated clean, source-only, and opposite conditions. At the oriented residue place of characteristic 1031 with live diagonal residue, Ū=559 and V̄=2, Lean proves that the diagonal residue satisfies

    952 + 594 ḡ + 532 ḡ² + 840 ḡ³ = 0.

The proof first identifies the actual omitted-row-3 incidence minor with the recorded polynomial at a root of the recorded degree-27 modulus. The original tableau supplies a vanishing minor, so the Bézout unit rules out the complementary factor H₂. A separate raw rank-one gate from the original tableau then forces the cubic. The identification uses small coefficient carries and a shared suffix, not a direct dense determinant evaluation. The archived quadratic affine word is included under its active RKCert module name to make the proof build from the main package; the historical snapshot is unchanged.

This proves a residue restriction, not that a cubic residue root lifts or that such lifts are impossible. It does not close the center-2 chart or the full SDIRK8 lower bound.

Both canonical builds passed on Lean 4.36.0. Run inside `ai-generated/lean`:

```sh
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualMinorAudit
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2PhysicalAudit
```

The 31 minor and 14 physical audit entries use only `propext`, `Classical.choice`, and `Quot.sound`.
