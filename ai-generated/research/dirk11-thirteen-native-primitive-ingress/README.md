# Exact native DIRK11 moment and primitive inputs

This packet advances the actual [real D360 ingress](../dirk11-thirteen-real-triangular-ingress/)
to the native [dual flag criterion](../dirk11-thirteen-k3-dual-native/).
It proves the key weighted and ghost moment transfers and the complete
primitive membership block, with the reverse vector formulas and a
few literal stage reads still explicit inputs.

* [DIRK11RadauGhostQuadrature.lean](../../lean/RKCert/ReviewedNative/DIRK11RadauGhostQuadrature.lean):
  `ghostSolve` constructs the six unknown masses from the exact
  transposed Vandermonde, leaving all known masses unchanged outside
  those slots. `eight_ghost_moments` derives the two remaining moments,
  not as pointwise assumptions: reduce by the monic six-node
  annihilator, apply exact affine change of variable and anchored
  Radau orthogonality, and cancel the remaining polynomial integral by
  parts. It uses the actual scalar coupling
  $g\Gamma=b(\delta-\varepsilon H_c)$ after multiplication by the two
  Radau factors and the origin factor, in variables $U=zX$, $H_c=U J_4(U)$.
* [DIRK11WeightedPrimitiveReads.lean](../../lean/RKCert/ReviewedNative/DIRK11WeightedPrimitiveReads.lean):
  the five reverse weighted vector reads imply the native weighted
  adjoint field and all their allowed weighted primitive moments.
  At low grade, the pure $a$ read and origin read leave a five-site
  Vandermonde, yielding the weighted-coordinate support cancellation.
  The reverse identity extends linearly to degree-capped polynomials;
  with the same three `V` reads it derives the two short ghost adjoints.
  These are not extra candidate premises.
* [DIRK11RadauPureRow.lean](../../lean/RKCert/ReviewedNative/DIRK11RadauPureRow.lean):
  the actual three-tap pure forward row, with two quadratic Radau
  roots and the anchored zero, supplies all five pointwise stage
  quadratures. Two initial moments and the quadratic recurrence
  prove all five without any matrix hypotheses beyond this one row.
* [DIRK11GhostPrimitiveReads.lean](../../lean/RKCert/ReviewedNative/DIRK11GhostPrimitiveReads.lean):
  the three genuine reverse $V$ vector reads prove all ghost primitive
  moments in allowed degrees for $k=0,1,2$. The proof keeps the true
  $\nu H_c$ correction at $k=2$ and cancels it by Jacobi orthogonality
  (only the permitted degree can appear). The origin correction makes
  no contribution because its clock is zero.
* [DIRK11AllPrimitives.lean](../../lean/RKCert/ReviewedNative/DIRK11AllPrimitives.lean):
  uses those weighted/ghost reads and the two literal early Radau
  coordinates to recover the old three coordinates by a Vandermonde.
  A grade-four barycentric subtraction discharges the only remaining
  ghost moment. `all_primitives` concludes every exact primitive
  membership required by `DualMoment11.Data`, including the two zero
  primitive bands without assuming them.
* [DIRK11NextBush.lean](../../lean/RKCert/ReviewedNative/DIRK11NextBush.lean):
  computes the exact normalized order-twelve bush defect on the
  actual tableau row sums,
  $$12\mathbf b^{\mathsf T}\mathbf c^{11}-1=J_5(z)/(152460J_4(z)).$$
  The independent native theorem `exists_real_d360_exact_quadrature`
  proves the previously constructed concrete real seven-node
  quadrature has degree exactly ten; its degree-eleven bush read is
  strictly below one. `no_native_order_twelve` uses the actual
  repository definition of `HasOrder`.

* [DIRK11LiteralOrderBridge.lean](../../lean/RKCert/ReviewedNative/DIRK11LiteralOrderBridge.lean):
  `LiteralReads.exact_order` concludes native `HasOrder 11 A b` and
  `¬HasOrder 12 A b`. The eight reverse vector reads (five weighted,
  three `V`), two low action data (dirty column in the span of the
  dirty and barycentric columns, and the single barycentric action at
  the first pure stage), and ordinary literal stage reads suffice.
  No abstract lowering caps, primitive memberships, or ghost adjoints
  are assumed. In particular, the eight vector identities themselves
  prove the remaining barycentric action coordinates after the one
  first-pure read.

The compact [DIRK11RealIntervals.lean](../../lean/RKCert/ReviewedNative/DIRK11RealIntervals.lean)
supplies a fully kernel-checked soundness theorem for an exact real
arithmetic circuit. Addition, multiplication, and guarded reciprocals
have explicit rational interval proofs, and rounding is only outward.
It is separate from the order argument. The concrete circuit's large
closed arithmetic computation is **not** asserted as a kernel theorem
in this packet.

Still needed for an end-to-end actual width-13 Lean tableau: wire the
triangular real arithmetic to the literal normalized row formulas;
prove the reverse weighted and $V$ surplus identities for all specified
entries; prove the two low action reads and early Radau scalar taps
(including the fourth-grade ratio); supply row sums and triangularity.
The mathematical proof and exact interval replay give these facts
outside Lean. No analytic root theorem or matrix fit is silently assumed
for a full existence claim here.

## Replay

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RadauGhostQuadrature
    lake build RKCert.ReviewedNative.DIRK11LiteralOrderBridge
    lake build RKCert.ReviewedNative.DIRK11RealIntervals

See [verified.txt](verified.txt) for exact source hashes and pinned kernels.
