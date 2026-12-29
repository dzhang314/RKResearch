# Formal certificate: the recursive feasible module

The arbitrary-ring row-module theorem in Section 1 of the adjacent
written packet is now formally proved by
[PrefixRowModule.lean](../../lean/RKCert/ReviewedNative/PrefixRowModule.lean).
The original replay and its checksums are unchanged.

The implementation uses the repository's literal rooted trees (ordered
syntax); it imposes all equalities forced by their evaluations rather than
assuming an unordered canonical form. The recursive definition starts
at order zero, whose prefix space has no coordinates. At each successor
order it takes the span of root monomials evaluated on the preceding
feasible module. This is equivalent to the written order-one start.

The formal results are:

- Every stage row, and hence every output row, belongs to the recursively
  defined module over any commutative semiring.
- Every element of this module is realized by a finite RK tableau.
  The proof uses adjoining a stage and taking block sums, with no
  division. The same equivalence holds for explicit tableaux over
  any commutative semiring and for any prescribed common diagonal over
  any commutative ring (no invertibility or nonzero condition imposed).
- A single finite matrix realizes all feasible prefixes, by varying
  only its output vector, precisely when the feasible module is finitely
  generated. This is proved for unrestricted, ERK, and prescribed-diagonal
  SDIRK matrices.
- Shared algebra sampling and prefix-layer constructions have been
  generalized from fields to commutative semirings (ERK) and rings
  (prescribed diagonal), and strengthened to use a stage matrix
  independent of the chosen output functional. In particular an
  arbitrary s-stage matrix has a single p*s-stage explicit
  realization of every output's prefix through order p. The analogous
  prescribed-diagonal construction has the same width.

The finite-field canonical tree normalization, optimal universal
stage count, pairwise-unit-separated interpolation, and the product
ring refinement remain written proofs in the adjacent packet; the
exact replay is unchanged. The formal row-module criterion is about
prescribed elementary weight assignments without a stage-width
constraint, not about classical minimum stages at a given order.

Audit: ai-generated/lean/AuditPrefixRowModule.lean (38 declarations,
including four new uniform sampling/layer theorems) and the existing
AuditFiniteAlgebraSampling.lean (43 declarations). All 81 checked on
Lean 4.34.1, 4.36.0 and 4.37.1, with the corresponding mathlib pins.
Only standard Lean axioms; no sorryAx.
