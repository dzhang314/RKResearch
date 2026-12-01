# Literal allowed-block mass and the paid rank-four hyperplane

The allowed chronological set consists of original nonzero weight
coordinates and physical origin, even if origin is raw. For each
exact original numerical clock, take the signed sum over this full
allowed block. It is zero for every row in the rank-three allowed
dual by true reflected clock invariance, mask localization, and the
constant E6 column.

For the actual literal entirely-raw exact-eight chart at minimum
pure rank six, any original primitive step-two row with a nonzero
allowed block read selects a marked clock a. The row and its first
two reflected-clock advances all lie in W=Ann(E6), of rank five.
Together with L, the stable allowed rank-three dual, it makes a
rank-four span. If the first clock advance escaped that span, it
would fill W, and the second advance would make all of W clock
invariant, contrary to the actual reverse clock gain. Therefore the
rank-four span is invariant. Localizing the marked read makes its
extra line supported solely at a. Every primitive step-three row
and its first clock advance are paid in W, so such a row must lie in
the invariant hyperplane or W would again be invariant. In particular
all primitive step-three rows have zero allowed-block mass off a.

There is no assumption that the initial mark is the quadratic row
itself, no transfer of ordinary order to another tableau, and no
chronological cutoff exclusion in this standalone module.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv is the direct exact public boundary. Put its checked
object and pinned Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightPaidClockBlock.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightPaidClockBlock.lean

Both printed endpoints use only [propext, Classical.choice, Quot.sound].
Worker wall time 9.195 s.
