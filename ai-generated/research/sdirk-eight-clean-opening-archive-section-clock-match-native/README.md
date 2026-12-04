# Matching the actual clock polynomial to its finite receipt

The reusable circuit map fixes the first variable at an integer
and retains the second as a univariate packed expression. At g=1,
U=559 it identifies the existing symmetric clock tensor with the
independently checked S receipt over ZMod 1031, as polynomials
in V. Only nineteen carry entries are generated. The bounded
arithmetic check uses a local recursion depth of 2048; it does not
raise heartbeat, wall-time, or memory limits.

No historical source or receipt is copied into this packet.
The generator uses pinned original tensor and receipt blobs.
The replay reproduces the two proof objects and exact audit.
The audit checks the generic circuit value, packed finite
equality, and actual S identity using only propext,
Classical.choice, and Quot.sound.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_MAP" \
      --ancestor "$VERIFIED_BEZOUT" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_MAP" \
      --ancestor "$VERIFIED_BEZOUT" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output "$FRESH"

The I3 equation, its match to the finite receipt, and any
projection, algebraicity, valuation, or stage-count conclusion
are outside this packet.
