# No original real width-19 DIRK14 tableau has full-E11 gain at E9 to E10

**Result and scope.** There is no real ordinary lower triangular
order-14 width-19 tableau whose genuine dimensions
`(dim E7,...,dim E11)=(14,15,16,18,19)`.
This is exactly the original M4 double-gain cell, not an
exclusion of the other three full-E11 gains or an unrestricted
stage bound. No C(2) or terminal assumption is added:
they follow at the original tableau from the pinned dispatcher.

## 1. Original ingress and exhaustive pair of core ranks

Use §3, M4, of the
[original four-gain dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md).
It first pays the real C(2) hypothesis, actual marked origin and
literal terminal-one row, the true M4 and M5 capacities, and the
forward/reverse invariant ranks. In this actual M4 gain its prior
exact exits leave only `f4=2`, `f5=3`, `1<=k,z<=2), and some
nonzero numerical q-pool. All other fourth/fifth rank possibilities,
k=0, and numerical q-pool cancellation were already excluded in
that exact chart; the dispatcher links their individual proofs.

The three small core-rank cells close directly:

| Actual reverse / forward ranks | Complete packet |
| --- | --- |
| (1,1) | [Original visible or invisible one-one exit](../dirk14-m4-one-one-complete/README.md) |
| (1,2) | [Original one-reverse, two-forward exit](../dirk14-m4-two-forward-one-reverse-complete/README.md) |
| (2,1) | [Original two-reverse, one-forward exit](../dirk14-m4-two-reverse-one-forward-complete/README.md) |

The (2,1) result uses older guarded scalar programs where their
genuine assumptions are paid at M4; it does not assume an earlier
M5 gain. Its exact publication inputs are listed separately below.

## 2. Complete (2,2) clock decision

For (2,2) use the exact two-core low-head classification reached
by the dispatcher. Its nonidentity remainder is
`G+SP=Z K0`, where G=x L7'/56. If the second forward core clock
tau is nonhead, K0 has degree seven and Z is constant. If it is
active, K0 has degree six and Z is nonzero of degree at most one.
All decisions refer to the actual class or calibrated effective
coordinate, not to an arbitrary duplicate raw row.

* **Nonhead.** If G(tau) is nonzero, use the
  [off-grid nonhead exit](../dirk14-m4-two-two-offgrid-no-head-exclusion/README.md).
  Otherwise use the
  [fixed-grid nonhead exit](../dirk14-m4-two-two-no-head-complete/README.md).
* **Active, G(tau) nonzero.** A nonzero constant remainder is
  the [constant exit](../dirk14-m4-two-two-active-constant-exclusion/README.md).
  For affine Z=omega(x-sigma), if sigma=tau use the
  [remainder-root exit](../dirk14-m4-two-two-active-remainder-root-exclusion/README.md).
  If sigma differs from tau, use the
  [complete affine off-grid exit](../dirk14-m4-two-two-active-offgrid-affine-complete/README.md).
  This last result handles every placement and multiplicity of sigma,
  including a zero of G or P, and tau=1 retaining the actual terminal.
* **Active at the origin.** If P(0) is nonzero, the true first
  origin read gives distinct local entrances, so use the
  [distinct-entrance exit](../dirk14-m4-two-two-active-grid-distinct-traces-exclusion/README.md).
  If P(0)=0 use the
  [literal pure-origin exit](../dirk14-m4-two-two-active-literal-origin-exclusion/README.md).
* **Active at a proper root of G.** At the earliest physical
  greedy-prefix carrier of t_C, its effective scalar clean is
  either first or later. Use the
  [first-clean exit](../dirk14-m4-two-two-active-grid-first-clean-exclusion/README.md)
  or the [later-clean exit](../dirk14-m4-two-two-active-grid-late-clean-exclusion/README.md).
  These are valid for P(tau)=0 or nonzero, with simultaneous or
  distinct span entrances. No positivity of an individual physical
  weight at the exceptional clock is needed.

This covers nine disjoint endpoint paths for (2,2), followed by
the four exhaustive core-rank pairs. It never modifies the
original tableau or spends E10 as the smaller numerical trace.

## 3. Exact pinned reproducibility and publication order

    python3 -B verify_inputs.py
    bash replay.sh
    lean -j1 M4Join.lean
    sha256sum -c SHA256SUMS

This is a proof join, not a new finite arithmetic or a complete
native RK theorem. Its replay verifies all direct endpoint
manifests and the disjoint finite rank/clock census. The actual
rooted calculus, ordered-field arguments, and underlying arithmetic
replays are in the individually pinned theorem packets. To replay
this join before publication, set RK_M4_INPUT_ROOTS to a colon-
separated list containing both the public and private research
directories; a packet is selected only by its exact pinned bytes.

PUBLICATION-21.tsv inventories the minimal unpublished **executable**
pin/shell closure of the (2,1) packet, in valid topological order
against the public f4983d7c tree. Existing original-dispatch and
one-core-low-head pins are already present. The 13 missing direct
M5 disjoint directories plus the separately used quartic-reverse-
fourth directory are the 14 prerequisite folders; the M4 endpoint
is fifteenth. All 15 private Lean sources already have module headers.
Old prose links in those borrowed packets can point to additional
background M5 studies; the sections actually used by (2,1) are
specified in that endpoint's mathematical manuscript, and broader
M5 dispatch is not one of its premises. Preserve frozen hashes
and rewrap this join only if a published dependency byte changes.
The two new (2,2) endpoints themselves already pin the public
byte versions of their dependencies.
