# Native causal signed chronology: from ten actual reads to two no-plane theorems

`SignedChronology.lean` imports the stock-Lean finite matrix and rooted
definitions from the [signed normalization](../dirk13-rank-one-normalization-native/README.md).
Over any field with the stated nonzero 5, `proper_plane_from_ten` and
`mixed_fourth_from_ten` prove two physical no-plane assertions used in
the [three-regular](../dirk13-real-quadratic-three-regular/README.md) and
[third-vertical](../dirk13-real-quadratic-third-vertical/README.md) branches.
They require arbitrary lower triangular N and the original ten signed
scalar/head monomial identities, not exactness for trees of a putative
reversed RK tableau. No positive-weight or single-amplitude hypothesis.

Here a *plane* means two independently weighted physical rows at the
same numerical y, with nonzero determinant of the two pairs (v,h).

* `no_vertical_after_one_scalar` applies Nv=yv and N(yv)=vy²/2+h
  to (y−t)v and proves that a scalar-zero observation after a prefix
  whose scalar observations all have label t must also have zero head.
  The diagonal is not set to zero. `same_clock_pair_history` and
  `move_three_taps` verify the exact coefficient transfer through a
  same-clock pair dependency for BOTH scalar/head evaluations, even
  if a net mass vanishes. These are feature transfers, never an
  assertion that all nonlinear rooted trees survive a row fold.
* `null_read_projection` derives v R_f=h B_f from two actual
  row outputs of a feature and its clock multiple whose inputs vanish
  strictly before the present row; its possibly nonzero own diagonal
  cancels. `true_new_label_root` derives the two-feature determinant
  for either a new scalar or a true vertical. `true_plane_zeroes`
  uses BOTH independent physical rows to force both gap functions
  individually zero. `fourth_scalar_gate` proves the earlier hull
  eliminant without dividing by the apparent double-slope pivot H.
* `TenBasis` contains exactly six scalar reads at degrees 0–5 and
  four head-only reads at degrees 0–3, with the factor 60 clearing
  the formal scalar primitives. The correction to a scalar read is
  a clock-function times the physical h; these two applications do
  not even require its usual degree bound. `three_from_ten` CHECKS
  the three actual read payments for every input
  60[v(Y−z)(a+bY+cY²)+h(d+eY)] and its first TWO clock multiples.
  At a completed plane with the input zero through it, comparing
  the two true signed outputs kills all three formal primitives.
  The explicit scaled beta moment matrix has adjugate giving
  5a, 5bz and 5cz², so at proper z it kills every coefficient.
  This tests all three degrees, not merely an unknown square.
* With a monic two-site hull p this proves a proper plane requires
  at least four preexisting inclusive scalar labels. The other two
  labels need not be distinct or nonzero. Separately, if the prefix
  satisfies h=v·p(Y) off z with p any **nonzero** polynomial of degree
  ≤2, a second physical direction at proper z is impossible. This
  checks all three genuine mixed inputs including scalar degree five
  and marked degree three. It therefore formalizes the repeated-fourth
  exclusion used AFTER the separate chronological gate has identified
  the surviving local geometry.

To replay with either of the four supported stock releases, use a
fresh temporary directory D for that same release. From the parent
research tree run the corresponding lean executable first on
`dirk13-rank-one-normalization-native/RankOneNormalization.lean`
with `-o D/RankOneNormalization.olean`, then set `LEAN_PATH=D` for
`lean dirk13-signed-chronology-native/SignedChronology.lean`.
The seven substantive layers here are native, but the full upstream
tableau-to-flag rank dispatch and all parameter-specific fourth/fifth
factorizations are not claimed as end-to-end Lean by this packet.
