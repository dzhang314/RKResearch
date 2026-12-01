# Selected-peer ratios for the complete original fourth-last clock block

An allowed clock pool which contains r=14 and lies in r,q,p is
the literal r coordinate plus selected q,p coordinates, with no
possible earlier allowed representative. Normalizing a zero
mass of any original row uses only its individual r,q,p
b_i*y_i denominators. The selected q,p ratios use the actual
allowed-block indicator and the original b_i*y_i relative to
the same quantity at r. These ratios annihilate the exact
clock differences with r, even for signed weights.

This algebra retains all permitted q,p duplicates and makes
no claim that an older clock pool can be cropped to this tail
or that any original chronological cut has been excluded.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv records the exact normalized-tail sibling.
Put that object and the pinned original closure on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightFourthLastRatios.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightFourthLastRatios.lean

All three endpoints use only [propext, Classical.choice, Quot.sound].
Worker wall 1.837 s; only the hygienic unused-r0 lint (that
denominator cancels structurally in the displayed equality).
