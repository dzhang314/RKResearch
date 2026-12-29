# Certified transfer and local normal-form ingredients

[AlgebraCover.lean](../../lean/RKCert/ReviewedNative/AlgebraCover.lean)
proves that an algebra map intertwining extension operators preserves
every rooted-tree weight; that a quotient of a subalgebra of an
ambient finite algebra inherits an algebraic model on the ambient
algebra; and that a monogenic cover transfers both uniform unrestricted
linear width and uniform prescribed-diagonal quasi-linear triangular
width. Zero diagonal specializes to ERK. The latter uses the
already-certified dyadic construction; the former uses the
already-certified univariate sampling and one sampling layer.
These are full tableau existence theorems conditional on the cover.

[CoverGrid.lean](../../lean/RKCert/ReviewedNative/CoverGrid.lean)
proves the coefficient detection mechanism used in the local cover:
a tensor-product Vandermonde grid separates every bounded exponent
coefficient family, and the graded grid theorem detects all coefficients
in an M-adic normal form, even for an arbitrary integral domain with
a field-valued residue map. It also certifies finite monic division
expansion and faithfulness of degree-bounded remainder representatives.
No separability hypothesis enters these arguments.

The standard Artinian decomposition, the assembly of actual local
polynomial quotient maps via the normal forms, and the monogenic
product/primitive-element characterization are still written mathematics.

The exact rational and imperfect-field replay verifies all 212 normal-form
basis columns on all twelve fixtures. The proof audit is
ai-generated/lean/AuditAlgebraCover.lean (9 declarations) on Lean
4.34.1, 4.36.0 and 4.37.1; only standard axioms, no sorryAx.

## Finite products of sampling curves

[ProductDyadic.lean](../../lean/RKCert/ReviewedNative/ProductDyadic.lean)
removes the need to identify the product of the monogenic local covers
with a single monogenic algebra. Sample each polynomial component on
the same sequence of distinct field elements, with one complete group
of component samples at each node. The grids are nested and the
coordinatewise degree filtration is multiplicative. A fixed linear
lift from a finite-dimensional quotient has a uniform degree bound.
Consequently the product itself has a uniform linear unrestricted
width and quasi-linear prescribed-diagonal triangular width, and both
bounds transfer to every quotient of its subalgebras.

The 13 new entry points in AuditProductDyadic.lean pass on Lean
4.34.1, 4.36.0 and 4.37.1 without sorryAx. This certifies the product
transfer directly; constructing the local cover maps and assembling
all Artinian factors remains to be formalized.

## Assembly of the local and global covers

[LocalNormal.lean](../../lean/RKCert/ReviewedNative/LocalNormal.lean)
certifies the normal form in an arbitrary joint target satisfying
the nilpotence condition. The coefficient array is indexed by total
ideal degree and bounded auxiliary exponents; its construction uses
monic division of each monomial coefficient and adds the resulting
arrays. Instantiating the joint target with the reference algebra and
all curve quotients obtains the *same* normal form in every evaluation.
The graded-grid injectivity theorem therefore proves kernel inclusion
for the actual multivariate polynomial maps. The first isomorphism
theorem gives the desired quotient of a subalgebra. A finite basis
shifted by polynomial representatives of its residues supplies
the generators whenever the reference has a nilpotent maximal ideal
with a simple residue field.

[ProductCoverAssembly.lean](../../lean/RKCert/ReviewedNative/ProductCoverAssembly.lean)
assembles all local covers into one finite product and reindexes
the factors without changing their quotient maps. The finite Artinian
decomposition by a common power of the maximal ideals proves the
cover theorem for all nonzero finite-dimensional commutative algebras
over infinite fields whose residue fields are simple. In particular,
the primitive element theorem proves this hypothesis over perfect
fields. The theorem `exists_bounds_over_perfect` now states the full
uniform tableau existence conclusion: linear unrestricted width
and quasi-linear triangular width, for every extension map and
every prescribed common diagonal, over every infinite perfect field.
The result includes fields of characteristic zero; it does not assume
the reference algebra is reduced or monogenic.

This proof avoids the separate theorem identifying the finite product
itself as monogenic, since the product sampler is directly certified.
The necessity of simple residue fields for a monogenic cover remains
a written result. No change is asserted to the classical RK
minimum-stage bounds for the exact flow.

All 15 entries of AuditLocalNormal.lean and all 7 entries of
AuditProductCoverAssembly.lean were checked on Lean 4.34.1, 4.36.0
and 4.37.1, with only standard axioms and no sorryAx. Combined
with the nine original cover entries and 13 product-sampler entries,
these are 44 audited declarations for the finite-algebra cover chain.
