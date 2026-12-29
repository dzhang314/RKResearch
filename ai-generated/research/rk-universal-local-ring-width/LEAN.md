# Lean verification of local and semilocal universal width

The stronger [direct residue proof](DIRECT-RESIDUE.md) is formalized
for arbitrary commutative rings at each maximal ideal and for every
finite family of distinct maximal ideals, including nonreduced rings,
with no Noetherian or unit-grid hypothesis. The original local theorem
is now a specialization of the shared proof; its public statements
and the previous checked proof remain in the repository history.

- `PrefixBatch.restrict_feasible` and `append_available_erk_rows`:
  restriction of the feasible module is surjective, and selected
  available root rows can be appended simultaneously using only old
  stages. The original `append_chosen_erk_rows` is a specialization.
- `IdealPrefixReduction.span_reduce_iff`, `common_multiplier`,
  `scaled_root_congruence`: intrinsic residue generation, the determinant
  trick and polynomial congruence for scaling root inputs.
- `LocalPrefixBasis.extend_with_generators`: complete an independent list
  using vectors drawn only from a prescribed spanning set.
- `ResidueOptimalWidth.exists_optimal_erk` and `residue_lower`:
  the exact residue width at any maximal ideal is achieved by actual
  coefficients in the original ring.
- `SemilocalUniversalWidth.exists_residue_family_erk`: simultaneous
  residue-spanning explicit construction of sharp width for a finite
  family of distinct maximal ideals, using CRT and powered patching.
- `SemilocalUniversalWidth.semilocal_exact_erk`, `semilocal_exact_sdirk`,
  `semilocal_lower`: matching sharp bounds when the maximal-ideal space
  is finite. The same-width diagonal translation reuses the height-grid
  theorem.
- `LocalUniversalWidth.exists_optimal_erk`, `universal_lower`,
  `exists_optimal_sdirk`: unchanged public local-ring conclusions.

No localization, denominator elimination, or localized-module transfer
is required by the direct proof. The preceding written localization
argument remains available in the checksummed original README.

Audit entry points:
`AuditPrefixBatch.lean`, `AuditLocalPrefixReduction.lean`,
`AuditLocalUniversalWidth.lean`, `AuditPolynomialPrefixCongruence.lean`,
`AuditIdealPrefixReduction.lean`, `AuditResidueOptimalWidth.lean`,
and `AuditSemilocalUniversalWidth.lean`.
All checked on Lean 4.34.1, 4.36.0, and 4.37.1.
