# First-cofactor fit at the finite section

At g=1 and U=559, the original raw signed cofactor Q[0]
equals the original guard times the published thirteen
coefficient list in (Z/1031Z)[V]. The guard is not canceled.
There is no incidence, resultant or exclusion claim here.

The integer check fixes g=1 in the existing circuit and
uses base 2^272. Nineteen carry coefficients account for
the difference between the circuit and guard times q[0].
The generator reads pinned source tables and the published
section receipt, rather than copying either. The check
only raises the local recursion depth, not heartbeat,
wall-time or memory limits.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --library-root "$MAIN/.lake/packages" --output "$FRESH"

The runner checks the stock Lean 4.36.0 executable, the
pinned ancestor closure, generator output and the two-name
standard-only audit. Pass multiple ancestor overlays if
needed, with the verified structural raw-Q overlay first.
