# Native opposite-leading clock coefficient

The theorem reads the actual opposite-variable clock polynomial
at its prescribed cap 18, without any nonvanishing hypothesis.
A generic linear inner Horner argument and the tensor triangle
bound identify only the antidiagonal coefficient. The sum/product
variables are C u+X and C u*X: row j, column 18-j contributes the
original diagonal polynomial with multiplier u^j.

At U=559, exact accumulation of the original integer coefficients
and one 43-entry list check modulo 1031 identify this read with
the existing L receipt. The generic integer remainder theorem
requires only a commutative ring in which the modulus vanishes.
Consequently

    (archiveOppositeS g 559).natDegree <= 18
    (archiveOppositeS g 559).coeff 18 = eval lBlocks.flatten g

hold together in every commutative ring with 1031=0, including
residue-field extensions. The principal statement is
`CleanOpening.LeadingLHSection.archive_opposite_S_top_1031`
(in the existing full RKResearch namespace). The more general
`archive_opposite_S_top` reads the prescribed coefficient with an
arbitrary first opening in any commutative ring.

All three proof sources and the focused eight-declaration audit
passed stock Lean 4.36.0 with default settings and no diagnostics.
Only the permitted standard axioms appear. The exact coefficient
list check itself depends only on propext.

This does not identify the H incidence coefficient, prove a
common-root exclusion, imply valuation integrality, or exclude
an original tableau.

## Exact historical replay

The canonical ancestor pin remains
`829520b596858d8c833821510a765a829fb55c59`.
The checked ancestor engine reads the source blobs from this
exact Git tree (not from a possibly advanced worktree). It
still verifies each blob SHA1, the complete source/lock aggregate,
and every selected artifact SHA256, and also verifies any source
copy present with an overlay. This preserves the original object
closure after the independent ERK wrapper consolidation.

Reuse the exact existing fixed-cap source/object from the public
balanced-leading packet and the already audited LH receipt packet
(manifest 7c1f34c67666fee61989ab3defbc53d69fb34f9699f5eb533c4671aa832bae49).
The LH data source is not copied into this packet. Give its packet
path with the environment variable LH_RECEIPT_PACKET; its source
and object pins are independently checked.

A replay needs the corresponding exact prior object overlays:

```sh
LH_RECEIPT_PACKET="$LHPACKET" python -B replay.py --repo "$REPO" \
  --ancestor "$LEADING_OVERLAY" --ancestor "$SECTION_OVERLAY" \
  --ancestor "$LH_OVERLAY" --lean "$LEAN" \
  --library-root "$REPO/.lake/packages" --output "$FRESH"
```

Use `--verify-only` in place of `--output` to check the exact
10,500 historical object artifacts without running Lean.
