# Upper third-living cutoff at the original eight-internal-raw equality

The actual first three distinct nonzero living labels are chosen in
original physical order. Before and at the third such row, there can
be only the zero clock and those three living clock labels. Each
additional distinct living label must be represented at a later
original physical coordinate. Thus a set of L distinct living
labels gives L plus the zero-based third physical index at most 21.

With an entirely raw original F6 and exactly eight internal zero
weights, the earlier checked lower timing has already placed every
zero weight before the third such label, and its index is at least
eleven. The actual six distinct nonunit signed scores give the
upper index fifteen and hence all last three weights live. In the
original minimum literal-axis case the extra actual living unit
clock gives seven different living labels, giving upper index
fourteen and all last four weights live. Neither argument orders
the numerical clock values or assumes individual weight positivity.

The two outputs are conditional on exactly eight internal ones.
They do not eliminate that count, higher counts, or any remaining
entire width-eighteen chart.

## Rebuild

Exact Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Use the exact prerequisites including
`ERK12WidthEighteenMinimumEntireRawOffAxisEight` at `319db540`.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenOriginalThirdLivingLateBudget.olean" \
  ERK12WidthEighteenOriginalThirdLivingLateBudget.lean
```

Worker wall time 1.65 seconds. All three printed theorem
dependencies are exactly `[propext, Classical.choice, Quot.sound]`.
