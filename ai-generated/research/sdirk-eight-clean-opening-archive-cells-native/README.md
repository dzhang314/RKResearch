# Balanced archive word and integral table normalization

The two-head archived factorial pairing retains three explicit
divided-monomial coefficients of the ordinary opening. The exact
coefficient identity is over any commutative ring, and uses
the previously verified archived signed head for the far end.
With at most three inner letters, over a characteristic-zero field,

    g^6 * balancedArchiveFlow = 161280 * paid trace.

The mass, unshifted-clock and strict-step nine-cell tables then
match the checked integral tables, all with common scale 4.
The output-side clock reflection is kept explicitly. This step
cancels only g^6 and does not assume any row is independent or any
cofactor, clock, or individual weight nonzero. No fourth/middle
clock transport, resultant, or original-tableau exclusion is
asserted in this packet.

## Replay

Lean 4.36.0. Reuse P31 and the independently rebuilt archive-head
ancestor overlay (including its signed-word ancestors). Replay
both the leaf and the five-declaration consumer fresh.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_ARCHIVE_HEAD"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-archive-cells
