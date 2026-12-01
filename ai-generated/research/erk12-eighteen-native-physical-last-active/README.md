# The last active ERK12 index is the actual physical terminal

Over a characteristic-zero field, a strict original width-eighteen
tableau of ordinary HasOrder 12 has nonzero output weight at
`Fin.last 17`. If that weight vanished, strict causality and
`prefix_hasOrder_of_suffix_zero` would retain every ordinary rooted
identity on the literal width-seventeen prefix, contradicting the
native `HasOrder.erk_order_twelve_stages_field` floor of eighteen.
No weights in the retained prefix are changed. This argument applies
only to the actually zero output suffix, not to any structural,
weighted, or same-clock quotient studied elsewhere.

The module proves nonzero physical terminal weight, uniqueness of
the last-active index at the original physical end, and an original
`LastActive` witness at that index. Neither a rank hypothesis nor
global reverse alignment is used; the fact itself is not an
eighteen-stage impossibility.

## Rebuild

Lean 4.36.0, pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The only public prerequisites are the independently established
reviewed modules `RKCert.ReviewedNative.ERKOrderTwelveEndpoint`
and `RKCert.ReviewedNative.TerminalCapacity`. With their exact
objects and transitive prerequisites on LEAN_PATH, run:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenPhysicalLastActive.olean" \
  ERK12WidthEighteenPhysicalLastActive.lean
```

The original successful direct check took 1.32 seconds.
All three printed axiom lists are exactly
`[propext, Classical.choice, Quot.sound]`.
