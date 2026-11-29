# Exact restored physical ten-row block of real DIRK13

`RKResearch.Certified.Graded.DIRK13Tail.exists_actual_restored_reads`
unconditionally constructs the ten new rows over the reals, with their
true signed weighted transpose, actual three-copy geometry and literal
rank-one restoration. They are upper triangular in reverse indices,
hence lower triangular in forward chronological order. The exact
ordinary rooted-order proof is not a premise. The old eight-row decoder
and final eighteen-row fold are separate.

The [signed transpose](../dirk13-eighteen-native-signed-transpose/README.md)
uses the [same actual twelve-site scalar rule](../dirk13-eighteen-native-scalar-rule/README.md),
the same quotient weights and all physical splits. This packet proves:

* At each prescribed proper site the single polynomial quotient
  `L₆/(X−Xᵢ)` is paid by the degree-six density identity. It gives the
  exact cofactor relation `Mᵢ hᵢ = −s^4 Xᵢ/γ`, where `γ` leads
  the **scaled** native density polynomial. The two added proper heads
  have this same formula by definition. The derivative of the full
  hull at such a site is `−Xᵢ B(cᵢ) K₈'(Xᵢ)`, with the true
  eight distinct proper sites. The physical signed H weights therefore
  annihilate `B P6` by the degree-seven barycentric coefficient identity.
* The repeated pair's signed G weights cancel exactly, and its two
  equal physical half weights combine to their one cardinal weight.
  Together with the three old copied outputs this gives all thirteen
  nonzero physical weights, exact ordinary scalar quadrature through
  degree twelve and the same strictly negative normalized order-14 bush.
* Write `F=B²` and `σ=F'`. At the three copies both `F` and
  `σ` vanish. The literal last-column divisor in reverse indexing
  is nonzero. The correction makes `N σ=F` exactly. The signed pairing
  test at G, H and YH uses the exact H/G annihilation above. For the
  six degree-zero through degree-five scalar moment rows it follows
  from the full (old-plus-new) scalar integration by parts; old entries
  vanish at the actual copied clocks. Thus all nine physical transpose
  reads are preserved, including the affine H action.

The auxiliary diagonal matrix in `D13RestoreLiteral.lean` is used
only to instantiate the existing scalar integration-by-parts theorem
at a clock vector. It is not the physical DIRK matrix. The corrected
ten-row block is the actual signed transpose with its correction,
not this auxiliary matrix. The proof uses no positive-weight premise.

## Replay

Use Lean 4.36.0 / Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, checked
`D13WeightedReads` and scalar/root dependencies, and the repo's
`RKCert.ReviewedNative.DIRK13HermiteLow` transitive dependencies.
With those on `LEAN_PATH`, build `D13BarycentricPay.lean`,
`D13Outputs.lean`, and `D13RestoreLiteral.lean` in that order
using `lean -j1 -M4400 -o …`. The final two native endpoint reports
and all seven printed payment/output reports have only
`propext`, `Classical.choice`, and `Quot.sound`.
