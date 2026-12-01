# A causal donor-clock floor in the original ERK12 entirely raw chart

Suppose the original pure sextic F6 is entirely supported on
zero-weight physical rows. Any nonzero living original row
then has at least three distinct nonzero predecessor clocks.
Otherwise the causal vector X(X-a)(X-z) on those predecessors
and its first two clock multiples are zero. The true row
monomial identities through degree five integrate these
three vectors exactly. The explicit linear combination with
multipliers 180 x^2, -720 x, and 600 gives x^6 = 0, contrary
to the living row's clock x being nonzero. There is no
positivity or numerical clock ordering premise.

Under original ordinary HasOrder 12, the first bush moment
earns a nonzero living clock, so an actual earliest such
physical row exists. Its three distinct nonzero predecessors
are necessarily all original raw rows. The theorem counts
actual predecessor abscissae and never shortens the tableau
or treats a nonzero clock as a nonzero matrix entry.

This is an original causal cut for the entirely raw chart,
not its full exclusion.

## Rebuild

Lean 4.36.0, pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Use the direct public
`ERK12WidthEighteenMinimumEntireRawLivePrimitives` module
and its exact prerequisites on LEAN_PATH.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenMinimumEntireRawDonorClockFloor.olean" \
  ERK12WidthEighteenMinimumEntireRawDonorClockFloor.lean
```

The original successful direct check took 2.35 seconds.
All three printed axiom lists are exactly
`[propext, Classical.choice, Quot.sound]`.
