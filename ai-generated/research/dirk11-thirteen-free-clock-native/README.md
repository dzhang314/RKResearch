# Three scalar reads transfer order eleven across a rank-two clock move

[`DIRK11MovingClock.lean`](../../lean/RKCert/ReviewedNative/DIRK11MovingClock.lean)
proves `Data.move_three_reads` on the actual `RKResearch.HasOrder` API over
any commutative ring. Given the [fixed-tableau dual-moment certificate](../dirk11-thirteen-k3-dual-native/)
and a rank-at-most-two update of the tableau, it proves order eleven for
the new tableau from the following local inputs:

* Both update columns lie in the old grade-four band, and the new row
  sums agree with the old ones off the one moving (dirty) stage.
* This stage is not the origin; both weights $b_d,g_d$ vanish there.
  The old grade-three basis vector is supported at this stage. At a
  distinct probe stage $y$, the old complementary grade-four basis
  vector has a **unit** coordinate.
* Exactly three new scalar primitive reads vanish: $E_2(d)$, $E_2(y)$
  and $E_3(y)$, where $\mathbf E_m=mA\mathbf c^{\,m-1}-\mathbf c^{\,m}$.

There are **no** new hypotheses about the higher primitives, higher
operator actions, clock padding, products, or any scalar quadrature.
`Data.birth_change_four` proves in the kernel that the change of every
primitive vector lies in the fixed fourth band. The fixed certificate
supplies its old membership; the two grade-four basis coordinates,
followed by a scalar unit cancellation, suffice in low degrees.
`Data.move` is a more general version for an arbitrary update with
image in the fourth band; `Data.move_two` deduces the range from the
two displayed outer products. The old and new tableaux need not have
the same affine clock coordinate.

For the [D360 moving-clock family](../dirk11-thirteen-free-dirty-clock/),
the two columns are multiples of the dirty unit vector and the
five-ghost barycentric vector. The two Radau equations and dirty
trapezoid give the three scalar reads. These field-specific numerical
and polynomial statements, and the number-field construction of the
old `Data`, have not been instantiated in Lean. The theorem certifies
the transfer of **order at least** eleven. The family's exact
order-twelve obstruction is established separately in the exact packet.

## Replay

With a matched repository toolchain and Mathlib checkout:

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11MovingClock

The module passed separate kernel checks on Lean and matched Mathlib
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. See the [receipt](verified.txt)
for the tested source hash, all pairing hashes and printed axioms.
