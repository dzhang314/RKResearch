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

Audit entry points: `AuditIntegerNewtonDifference.lean` and
`AuditIntegerNewtonMatrix.lean`.

The remaining formal work is the specialization to the finite
unordered tree signature model, the weight recursion induction paying
the symmetry hypotheses of the factorization, integer/binomial Newton
generation, and the residue width formula. There is no claim that the
complete integer theorem is native yet.
