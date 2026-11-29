# Literal real D360 clock and native support / Jacobi quadratures

This packet advances the [exact mathematical DIRK11 proof](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md)
toward an actual characteristic-zero Lean instance. The following pieces
operate on the repository's actual rooted-tree and tableau APIs.

* [DIRK11D360Polynomial.lean](../../lean/RKCert/ReviewedNative/DIRK11D360Polynomial.lean)
  contains the actual ascending integer coefficients of the primitive
  degree-360 factor from the two-ghost projection.
  [DIRK11D360RealRoot.lean](../../lean/RKCert/ReviewedNative/DIRK11D360RealRoot.lean)
  proves `D360.exists_real_clock`: there is a real root strictly between
  $4/9$ and $5/11$. Both endpoint signs are established by
  kernel-checked integer evaluations after clearing the positive
  denominator, followed by the real intermediate value theorem.
* [DIRK11SupportGeometry.lean](../../lean/RKCert/ReviewedNative/DIRK11SupportGeometry.lean)
  supplies the six-pure-node Vandermonde cancellation, five-ghost
  grade-three cut and four-ghost cut at grade four. It constructs the
  weighted barycentric ghost column and proves its four zero moments
  using the highest coefficient of the five-node Lagrange formula.
  `SupportGeometry.hasOrder` discharges both `Data.weightedSupport`
  and `Data.early` on the actual `HasOrder 11` route. Only layout,
  nonzero gaps/weights and the two actual actions on the canonical
  columns are needed; no supplied rank statement or separate
  barycentric-moment assumptions survive.
* [DIRK11JacobiQuadrature.lean](../../lean/RKCert/ReviewedNative/DIRK11JacobiQuadrature.lean)
  derives exact signed seven-node quadrature through degree ten from
  the actual two shifted Jacobi polynomials. The lower seven moments
  are solved, not assumed, via the transposed Vandermonde.
  The kernel checks all eight polynomial orthogonality reads over the
  rationals by exact arithmetic, and proves the quotient/remainder
  transfer. The public `Jacobi.solved_scalar` supplies all eleven
  `Data.scalar` equations for actual physical row sums $1-zX$.

The literal source reproduces with `python3 -B read_polynomial.py`,
using python-flint 0.9.0; this checks equality with the positive
primitive degree-360 factor of the already published integer
projection. The Lean interval theorem itself uses no Python result or
unchecked numerical value. It is only the root ingress, not yet the
full real tableau theorem: the exact cofactor ingress and its
nonvanishing, the remaining real clock labels, the reverse weighted and
ghost actions, and remaining primitive memberships still need assembly
in Lean. Neither folded integer evaluations nor finite residues are
used to infer a characteristic-zero zero.

## Replay

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11SupportGeometry
    lake build RKCert.ReviewedNative.DIRK11JacobiQuadrature
    lake build RKCert.ReviewedNative.DIRK11D360RealRoot

All three pass the pinned Lean/Mathlib 4.36.0 kernel. Further tested
release pairs, if available, are in [verified.txt](verified.txt).
