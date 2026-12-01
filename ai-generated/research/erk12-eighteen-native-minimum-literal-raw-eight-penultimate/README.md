# Genuine original penultimate reverse seed in the literal exact-eight chart

For a strict original width-eighteen ordinary HasOrder 12 tableau
over a characteristic-zero field, assume minimum pure sextic rank,
an actual last-active E6 axis, entirely raw F6, and eight original
internal zero weights. This packet uses the already proved last-four
living timing, not just an abstract living count.

The original last active row is the physical last with reflected
clock zero. The physical penultimate is live and off unit: in this
literal entirely raw chart the actual terminal is the only living
unit row. By strictness only the terminal could contribute a
transpose tap at the penultimate, but its reflected stage weight is
zero. Thus the genuine quadratic seed at the physical penultimate
is exactly minus its original weight times the square of its
reflected clock, and is nonzero. This identity does not assume
alignment. A separate lemma assembles the genuine protected
two-row record if alignment is supplied. No broad quadratic label
count, rank-five exclusion, or width-eighteen conclusion is claimed.

## Rebuild

Lean 4.36.0, pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Direct public objects
are `ERK12WidthEighteenOriginalThirdLivingLateBudget` (7551c038)
and `ERK12WidthEighteenMinimumProtectedAligned`.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenMinimumLiteralRawEightPenultimate.olean" \
  ERK12WidthEighteenMinimumLiteralRawEightPenultimate.lean
```

Worker wall time 1.46 seconds. Both theorem endpoints print
only `[propext, Classical.choice, Quot.sound]`.
