# Original grade-seven pure profile and exact physical opening order

The first native file proves that the exact clock-tight E7 reads
agree on original allowed same-clock peers, including the possibly
raw physical origin. It constructs the actual pure primitive of
X D at grade seven and checks its terminal value is exactly 1/42.
Five ordinary moments separate the five true interior profiles
after normalizing that terminal read. Every actual grade-seven
pure is consequently proportional to J(X D) at all allowed rows.

The independent chronology file sorts the first two actual
measured living rows by physical index, not by numeric clock.
At cut eleven, the only earlier allowed reads before the first,
second and third are respectively the origin, origin plus the
first, and origin plus the first two clock labels. Raw peers
are not required to follow this order. The three nonzero labels
are actual original roots of D and are pairwise distinct.

These files make no finite table or cut-eleven contradiction claim.

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Use the exact ClippedAdvance and Cut11Census objects, as pinned in
PUBLIC_DEPS.tsv. The two files are independent once those imports
are available and can be verified serially in this order:

    set -e
    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    for f in ERK12WidthEighteenMinimumLiteralRawEightCut11PureSevenProfile \
             ERK12WidthEighteenMinimumLiteralRawEightCut11Chronology; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$f.olean" "$f.lean"
    done

All four printed endpoints use only [propext, Classical.choice,
Quot.sound]. Worker receipt: 2.327s and 1.398s respectively.
