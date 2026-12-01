# Original ERK12 width-eighteen incoming stages are distinct

For a strict width-eighteen ordinary HasOrder 12 tableau over
a characteristic-zero field, the actual incoming rows are
pairwise distinct. Otherwise a literal duplicate can be merged
into its earlier twin by the reviewed exact row-merge theorem,
preserving every ordinary rooted identity, strictness, and the
output-weight aggregation, in width seventeen. This contradicts
the existing native eighteen-stage field floor.

In particular the original physical second clock is nonzero:
strictness gives zeros in its row except for its first tap, and
a zero clock would make the whole row identically zero, the same
as physical origin. Neither arbitrary same-clock merging nor
truncation with a nonzero output coefficient is asserted.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
With exact public `ERK12WidthEighteenPhysicalLastActive` (b1083e8e)
and `RKCert.ReviewedNative.MergeEqualRows` objects and their
dependencies on LEAN_PATH:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenDistinctIncoming.olean" \
  ERK12WidthEighteenDistinctIncoming.lean
```

Worker wall 1.41 seconds. Both theorems print exactly
`[propext, Classical.choice, Quot.sound]`.
