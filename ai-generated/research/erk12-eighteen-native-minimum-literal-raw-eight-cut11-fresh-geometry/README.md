# Actual exact-eight cut-11 allowed prefix and two-fresh restrictions

At zero-based original physical cut 11, the complete allowed
prefix is exactly physical origin and the three measured nonzero
living rows. There is no extra early allowed row, even if origin
is raw, and every row at and after that third event is living.
Exactly two new nonunit original allowed pools remain, each with
nonzero signed weight and confined to actual rows 12–16.

If both new pools were quiet on primitive step three, one must
actually omit 12, hence the checked quiet four-tail shape is its
whole earlier pair {13,14}. The other new pool has its whole
allowed support at or after 12. The previously checked exact
four-late-donor contradiction then applies, whether or not it
uses 12. No allowed peer of either original pool is dropped.

Conversely, if primitive step two lies entirely in the allowed
dual, one of the two fresh pools must actually use original 12:
when both omit it, the checked no-step-two two-block theorem
applies to the complete four-tail pools. The other case is not
covered by this conditional result. The actual marked chart
and its possible compensator are not asserted by this packet.

These necessary statements do not exclude cut 11 or any other
remaining width-eighteen stratum.

## Replay

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With the exact published Cut12 dependency and Mathlib objects
on LEAN_PATH, run:

    set -e
    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while IFS= read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean"
    done < ORDER.txt

All five printed endpoints use only [propext, Classical.choice,
Quot.sound]. Worker times 15.593 and 4.249 seconds, harmless lint
only. The first wall was mostly startup/IO (2.920s user time).
