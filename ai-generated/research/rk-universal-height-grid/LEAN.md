# Native proof of the tree-height bridge

The subsequent Lean bridge instantiates the abstract height-grid
construction using realized tree signatures and preserves the prior
checksummed packet.

- TreeSignatureStability.lean: finite-depth codes embed by extension
  by zero at each new depth. The signature of a tree of height below
  the cutoff is unchanged under that embedding. Equal stable-depth
  signatures imply equal tree heights. Any coordinatewise smaller
  root signature is realized by a sublist of the root branches, hence
  a tree of no greater order or height.
- SignatureHeightModel.lean: use the actual signature class as the
  stage index. Its multiplicity vector on other classes is the
  zero-extended code restricted to actual signatures. This map is
  injective, is closed downward under componentwise comparison,
  preserves the exact height support, and satisfies the root
  multiplication identity. The proof applies equally when positive
  multiplicities must be reduced, provided the scalar power identity
  holds at the cutoff.
- optimal_height_grid and optimal_height_grid_sdirk: the resulting
  universal explicit or prescribed-common-diagonal tableau has exactly
  one stage per actual signature. No field assumption is used.
  universal_shift proves that adding one common diagonal preserves
  universal width without any blowup.
- ordinary_width_upper_ring gives the upper bound over any
  nonzero commutative ring with a sufficiently large unit-separated
  grid. ordinary_width_upper_ring_of_factorial_unit specializes
  this to the integer grid when $(p-1)!$ is invertible.
  Combined with Ordinary.ordinary_width_lower_ring, this is the
  matching upper/lower count of the actual ordinary signatures,
  i.e. unordered rooted trees through the cutoff.

The audits are AuditTreeSignatureStability.lean and
AuditSignatureHeightModel.lean. The existing grid, prefix and
chronological assembly audits form their proof dependencies. No
new stage bound is asserted for an individual classical method.
