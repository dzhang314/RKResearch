# Native algebraic core

The theorem in [README.md](README.md) is written and independently
replayed through cutoff nine. The following components are
kernel-checked on Lean 4.34.1, 4.36.0, and 4.37.1.

- `IntegerNewtonDifference.power_difference`: the univariate finite
  difference is a factorial times a Stirling number over every
  commutative ring.
- `monomialDifference_signed`, `monomialDifference_weight_zero`,
  `monomialDifference_equal_weight`, `monomialDifference_self`:
  literal multivariate signed binomial differences, with weighted
  grade support and the exact diagonal.
- `polynomialDifference_above`, `polynomialDifference_top`,
  `polynomialDifference_divisible`: higher-weight annihilation,
  top-weight coefficient extraction, and propagation of the
  multiplicity and factorial divisibility factors.
- `IntegerNewtonMatrix.differenceMatrix`, `stageMatrix`,
  `differenceMatrix_rank`, `differenceMatrix_det`,
  `stageMatrix_rank`: actual signed binomial matrix and integral
  stage formula, unimodularity and strict chronological support
  assuming a positive weighted rank and injective root multiplicities.
- `differenceMatrix_monomial`, `differenceMatrix_polynomial`:
  for a lower-closed family of multiplicities the literal finite
  matrix transform agrees with the polynomial differences.
- `symmetry_factorization`: grade zeros, diagonal symmetry factors
  and row divisibility give an integral diagonal-times-unimodular
  factorization.

- `IntegerNewtonRecursion.transformed_recursion` and
  `transformed_symmetry`: the full simultaneous induction on branch
  slots, proving the grade zeros, diagonal symmetry factors, and
  row divisibility for every column of a recursively defined weight
  matrix.
- `IntegerNewtonTree.grade_class`, `phi_weight`,
  `m_weighted_complete`, `tree_symmetry_factorization` and
  `stage_grade_zero`: specialization to realized ordinary tree
  signatures. The grade is the actual tree order, the recursive
  weight is exactly the Butcher weight vector, every paid exponent
  profile occurs, and the actual integer matrix has the asserted
  factorization and strict chronological support.
- `IntegerNewtonGeneration.stirling_poly`,
  `integer_power_newton`, `monomial_newton`, `root_newton`:
  the full Newton reconstruction for positive and negative integer
  inputs. The coefficient identity is a polynomial identity
  established on the infinite natural-number subset of the integers.
- `IntegerNewtonUniversal.feasible_eq_transformed`,
  `feasible_eq_canonical`, and `exists_integral_universal_erk`:
  the actual tableau realizes the entire intrinsic feasible prefix
  module over the integers, not merely a full-rank sublattice.
  The result holds at every smaller cutoff too, and reindexing by
  tree order gives a finite strictly lower-triangular Butcher matrix.
- `IntegerNewtonQuotient.feasible_eq_quotient_canonical` and
  `quotient_transformed_iff`: the same integral tableau, mapped
  along a surjective ring homomorphism, generates the feasible
  module over every quotient of the integers, with no unit or
  characteristic assumption.

- `DiagonalResidueRank.finrank_live`: for a surjective diagonal
  presentation of a module, the intrinsic residue basis consists
  exactly of the coordinates whose annihilator is contained in the
  maximal ideal. This accounts for nonzero nonfree cyclic summands.
- `IntegerNewtonResidue.quotient_residue_rank`: the mapped unimodular
  symmetry factorization gives precisely that diagonal presentation
  for the feasible prefix module over any quotient of the integers.
- `IntegerNewtonZModWidth.ann_at_prime_iff`,
  `primeCount_eq_rank`, `width_eq_valuationWidth`,
  `valuation_exact_erk`, `valuation_lower`,
  `valuation_exact_sdirk`: the maximal ideals of the integer
  residue ring are indexed by the prime divisors of its modulus.
  At each prime the surviving coordinates are exactly those whose
  symmetry factor is not divisible by its full prime-power part.
  Hence the sharp universal width is the maximum of the valuation
  counts, for explicit tableaux and tableaux with any prescribed
  common diagonal; the lower bound holds for all stage matrices.

- `IntegerNewtonGeneration.binomial_power_newton`,
  `monomial_newton_ring`, and `root_newton_ring`: the same
  reconstruction identities over every binomial ring. The previous
  integer entry points are specializations of this shared proof.
- `IntegerNewtonBinomial.feasible_eq_binomial_canonical`,
  `binomialEquiv`, `binomial_lower`, and `binomial_exact_erk`:
  the literal integer stage matrix generates the feasible space over
  every binomial ring, the resulting module is free on the ordinary
  tree classes, and the one-stage-per-class width is optimal over
  every nonzero binomial ring.

Audit entry points: `AuditIntegerNewtonDifference.lean`,
`AuditIntegerNewtonMatrix.lean`, `AuditIntegerNewtonTree.lean`,
`AuditIntegerNewtonZModWidth.lean`, and
`AuditIntegerNewtonBinomial.lean`.

The integral factorization and universal-generation theorems,
transfer to integer quotients, exact minimum-width valuation
formula, and binomial-ring version are now native. The separate
factorial-unit width theorem is also native via the height-grid
construction.
