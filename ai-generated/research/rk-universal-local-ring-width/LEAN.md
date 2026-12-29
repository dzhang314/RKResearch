# Lean verification of the local universal width theorem

The proof in [README.md](README.md) is formalized for local rings, including
nonreduced rings, with no Noetherian or unit-grid hypothesis.

- `PrefixBatch.restrict_feasible` and `append_chosen_erk_rows`: restriction
  of the feasible module is surjective; selected root rows can be appended
  simultaneously, using only old stages.
- `LocalPrefixReduction.span_reduce_iff`: Nakayama's lemma for the intrinsic
  residue quotient, rather than ambient coordinatewise reduction.
- `LocalPrefixBasis.extend_with_generators`: complete an independent list
  using vectors drawn only from a prescribed spanning set.
- `LocalUniversalWidth.exists_optimal_erk` and `universal_lower`: matching
  construction and lower bound, with exactly the residue-module dimension
  as width. Finite generation is the sole finiteness hypothesis.
- `LocalUniversalWidth.exists_optimal_sdirk`: reuse the same-width diagonal
  translation from the height-grid development, for every diagonal scalar.

The semilocal theorem remains mathematical. The additional
`PolynomialPrefixCongruence.patch_stage_prefixes` theorem supplies the
intrinsic congruences for simultaneous finite patching. Localization,
denominator elimination, and final generation of the module must still
be assembled for a full semilocal Lean certificate.

Audit entry points:
`AuditPrefixBatch.lean`, `AuditLocalPrefixReduction.lean`,
`AuditLocalUniversalWidth.lean`, and `AuditPolynomialPrefixCongruence.lean`.
All checked on Lean 4.34.1, 4.36.0, and 4.37.1.
