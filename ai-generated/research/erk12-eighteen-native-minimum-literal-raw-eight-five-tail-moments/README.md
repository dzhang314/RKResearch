# Fraction-aware original allowed-block moment payment

For a complete allowed block confined to the original
nonterminal tail 13–16, define each normalized forward tap from
the actual A applied to that block indicator, multiplied by its
original pointwise b_i*y_i and divided by the signed ordinary
block weight. The normalized transpose mass has three
literal terms (r,q,p); each normalized row input uses its own
paid nonzero b_i*y_i. Algebra cancels exactly this product rather
than assuming additional factor identities and retains the
actual signed block denominator.

The normalized original reflected stage-seed formula applies at
every written seed index k+1, so its terminal contribution is
zero from y_t=0. On the late three original donors it pays the
exact shifted moments for the quadratic, cubic and quartic seeds.
The cubic belongs to primitive step two and the quartic to
step three. For arbitrary transpose masses the actual terminal
row zero is supplied separately, not inferred from its clock.
The packet neither asserts complete late block chronology nor
an exclusion of any cut.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv gives the exact direct project predecessor.
With its checked object and exact pinned Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightFiveTailMoments.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightFiveTailMoments.lean

All five printed endpoints use [propext, Classical.choice, Quot.sound].
Worker elapsed 1.944 seconds. One nonlogical unused-B0 lint:
the transpose identity actually also rewrites at zero signed
block denominator, but the nonzero premise records the intended
normalized use; the separate seed formula needs that premise.
