# A genuine internal raw mark at a penultimate allowed singleton

The original quadratic seed h already pays every multiplier of the
reflected clock of degree at most three against E6. The argument
multiplies an actual E6 column by the degree-three numerical
polynomial and uses the degree-nine original rooted payment for h.
This does not assume rank four of the primitive reverse flag.

Assume an original strict Fin18 HasOrder 12 tableau over a
characteristic-zero field, rank-six pure F6, a genuine last-active
E6 axis, entirely raw F6, and precisely eight internal raw slots.
If the penultimate clock is singleton on allowed support (all living
slots plus physical origin even if raw), the penultimate h read is
nonzero. Its clock-local block is in the full h multiplier range
and must have a nonzero internal raw peer at the penultimate clock:
without such a peer the block would lie in the supported allowed
dual, which vanishes at its singleton read.

The full multiplier range joins the allowed rank-three dual to make
a stable rank-four subspace of the actual five-dimensional E6
annihilator. It cannot make a stable rank-five space. The actual rows
h and A-transpose h belong to this rank-four subspace. The latter
membership uses both the row and its reflected-clock multiple paid
against E6. Both original rows consequently vanish at any other
allowed singleton, including a possible allowed raw origin.

This conditional result does not assert either late-stage singleton
condition or exclude a chronological cut by itself.

## Replay

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
See PUBLIC_DEPS.tsv for exact direct public source prerequisites and
the internal-dual sibling. With their checked objects and pinned
Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightPenultimateMark.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightPenultimateMark.lean

Worker wall time 11.55 s. Both printed endpoints use only
[propext, Classical.choice, Quot.sound].
