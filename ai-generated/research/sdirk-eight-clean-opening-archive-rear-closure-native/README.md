# Rear-slot closure of the four archive cofactors

The only changed upstream source adds a nine-line public wrapper
for the rear row equalities already proved in the original rear
module. A separate consumer now obtains, for all four literal
archive cofactors over R[X], the factor X^4 D(U) D(V) without a
RearSlots hypothesis, where D(t)=t^3(t-1)^2(t-2). The coefficient
ring R is an arbitrary commutative ring; no division, rank, clean
chart, valuation, or stage exclusion is involved.

SOURCE-ORDER verifies the sole upstream patch, checks the four
unchanged intervening sources pinned at the parent, and builds the
new consumer and audit. The four intervening builds reproduce
each of their five prior artifact files byte-for-byte. The rear
module's source and three .olean-family artifacts differ; its
.ir and .ir.sig do not. The new audit checks three declarations,
with only propext, Classical.choice, and Quot.sound.

## Fresh replay

Use the verified pre-wrapper overlay and the same pinned Lean
and Lake packages. The runner reconstructs the changed source in
scratch from the pinned Git blob and the small patch. It does
not apply the patch to the supplied repository or copy any
unchanged source into this packet.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output "$FRESH"

## Historical packet replays

Once the new API is in the current source, the original rear
packet's *own* source checksum requires its publication snapshot.
Four later packets instead pin the old rear source and object
family through their ancestor locks. Their own source checksums
are unchanged. Replay those packets from their respective
publication snapshots with the matching verified older objects.
The pinned parent in each original replay still selects its
original transitive dependency snapshot.

| Packet name under `ai-generated/research/sdirk-eight-` | Checkout |
| --- | --- |
| clean-opening-archive-q0-rear-native | b9905d50a0b2206370eee9cdd26f31c39d1b1da4 |
| clean-opening-archive-front-exterior-native | f1a9f254c55491554f57b14a7431e04f9e76b593 |
| clean-opening-archive-exterior-pencil-native | 994e828a3823cb27005141a260789318705a989c |
| clean-opening-archive-normalized-columns-native | de20f5a20734a94723b6e1ef9b99fefd65bba883 |
| clean-opening-archive-constant-columns-native | 264d8c0648b3c92cc0be7c47b704e3f1f25dc0f1 |

For example, the original rear replay, with distinct absolute
paths for the historical checkout, older verified object
overlay, and fresh output:

    git -C "$MAIN" worktree add --detach "$HIST" b9905d50a0b2206370eee9cdd26f31c39d1b1da4 && (
      cd "$HIST/ai-generated/research/sdirk-eight-clean-opening-archive-q0-rear-native" &&
      sha256sum -c SHA256SUMS &&
      python3 -B replay.py --repo "$HIST" --ancestor "$VERIFIED_OLD" --lean "$LEAN" \
        --library-root "$MAIN/.lake/packages" --output "$FRESH"
    )

These historical instructions are centralized here without
changing the five earlier packets or their lock/checksum files.
