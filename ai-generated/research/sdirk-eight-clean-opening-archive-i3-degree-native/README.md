# Degree bound for the actual omitted-row incidence

A finite set of evaluations can identify this polynomial only
after its degree is bounded. Rather than expand the polynomial,
this packet bounds the pieces of the original incidence in order.

With the diagonal and first opening in the base ring and primitive
cofactors of degree at most d, the clock-pair budgets are
0, 0, d, d+6, d+6, d. The nodal words pay for those six pairs
and the signed tail, giving degree at most 4d+15. The rear
brackets add at most five degrees and their homogeneous clock
factors, and the three forward rows have bounds 4d+20, 4d+20,
8d+20. The original determinant consequently has degree at
most 16d+60.

Specializing the checked actual primitive cofactors at g=1,
U=559 in (Z/1031Z)[V] pays d=12. Thus the actual omitted-row
incidence has degree at most 252. This does not compare it to
the receipt or claim interpolation, a resultant or a stage bound.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --library-root "$MAIN/.lake/packages" --output "$FRESH"

The pinned replay checks the ancestor closure, rebuilds the five
proof modules and reproduces the exact nine-name standard-only
audit. Pass additional verified ancestor overlays in the recorded
priority order if needed.
