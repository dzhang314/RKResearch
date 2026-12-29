# Formal finite-prefix obstruction

The bounded-grade annihilator argument in this packet now has a shared
Lean core in [FilteredStump.lean](../../lean/RKCert/ReviewedNative/FilteredStump.lean).
It reuses the formal rooted-sum combinations, filtered diagonal-shift
infrastructure and stump definitions, instead of introducing a second
tree or polynomial calculus.

* Substitution into a stump of cost (H) increases the grade bound
  by at most (H); the resulting scalar is a linear pairing.
  Prefix agreement through order (p) implies agreement of all these
  pairings of combined grade at most (p-1).
* A combination of grade (G) whose stage values lie in a list of
  length (m) is annihilated by the rooted-sum product of its
  differences from the list entries. Its grade is at most (Gm).
* A nonzero square-zero algebra element cannot be annihilated by
  a product of distinct linear factors over the ground field.
  Neither can an element whose image in a field factor is outside the
  ground field. These facts are formalized separately.
* Finite-dimensionality of the dual and stump separation imply a
  uniform finite observation-cost bound; membership in the span of
  tree weights implies a finite-grade representative.
* Combining these statements gives the uniform obstruction
  (p<G s+H+1) to matching prefixes with (s) ordinary RK stages,
  independent of sparsity. Over a finite ground field (K), replacing
  the distinct stage values by all of (K) gives a uniform order
  obstruction independent of (s).

The uniform results are stated for a reachable observable algebra element
satisfying the square-free polynomial nonvanishing criterion. Both the
square-zero and field-factor criteria imply this hypothesis. The
finite-dimensional nonsplit algebra classification and the triangular
cycle obstruction are still written mathematics, not part of this
Lean certificate. Quantitative upper interpolation bounds are separate.

Audit: `ai-generated/lean/AuditFilteredStump.lean`, 26 declarations,
compiled on Lean 4.34.1, 4.36.0 and 4.37.1 with the matching repository
mathlib pins; only ordinary Lean axioms, no `sorryAx`. The original
checksummed replay packet remains unchanged.
