# The actual raw cofactors at the finite section

The four raw signed cofactors come from deleting one column
of the actual three-row clock pencil. This packet identifies
them with a small integer circuit without copying any cell
formula or coefficient table.

1. Reuse the integral plane, minor and determinant circuits;
   the scale from the actual rows contributes the factor
   4^6 to each signed cofactor.
2. Set g=1 and retain V as a variable. Use the fraction
   field of Z[V] to apply the characteristic-zero scale
   identity, then descend through its injective ring map.
3. Reduce the resulting identity in Z[V] coefficientwise.
   At U=559 this identifies all four actual raw cofactors
   with the same circuit in (Z/1031Z)[V].

This does not reduce a characteristic-zero tableau into a
finite field. No cofactor or guard is canceled, and no
identification with a finite cofactor receipt, incidence,
resultant, algebraicity or stage exclusion is asserted.

Use verified ancestor objects from the pinned source
closure and the stock Lean 4.36.0 dependency cache. Supply
additional `--ancestor` overlays, in their pinned priority
order, if the verified objects are split across them:

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --library-root "$MAIN/.lake/packages" --output "$FRESH"

Replay checks the ancestor source and object digests,
rebuilds the two proof sources and the fresh audit, and
reproduces both object bytes and the literal `AXIOMS.out`.
The only axioms reported are propext, Classical.choice and
Quot.sound.
