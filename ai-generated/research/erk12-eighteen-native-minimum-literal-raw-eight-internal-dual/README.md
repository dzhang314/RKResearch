# Original allowed dual for literal exact-eight ERK12

The mask changes only the test weights used for a support subspace,
not the tableau, clocks, original weights, or order. It permits
physical origin whether or not its original weight vanishes, and
permits all actual living coordinates. An allowed singleton means
only one coordinate on that exact allowed support has the clock;
there can be internal raw peers at the same numeric clock. A clock
projection of any row in the invariant allowed dual to a singleton
is an original coordinate row whose constant mass must vanish.

For a strict width-eighteen HasOrder 12 tableau over a
characteristic-zero field, with minimum pure sextic rank, true
last-active E6 axis, and entirely raw F6, the allowed E6 dual is
invariant under the original reflected clock. Relative to the
living-only computation the additional origin is paid by the exact
zero original clock and zero origin unit-model value. Independently,
eight original internal raw weights make the allowed dual rank
three and its complementary raw projection rank two; this rank
statement needs no literal-axis premise.

This is preparation for a localized late-clock contradiction, not
a new width-eighteen exclusion.

## Replay

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The public cold boundary PUBLIC_DEPS.tsv lists direct project
prerequisites and their canonical source hashes. Set LEAN_PATH to
the pinned Mathlib and existing exact public project objects:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightInternalDual.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightInternalDual.lean

All three printed theorem endpoints use only
[propext, Classical.choice, Quot.sound]. Worker wall time 2.54 s;
one nonlogical deprecated tactic rewrite name in the checked source.
