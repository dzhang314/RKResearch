# Whole earlier allowed-pool transport, retaining the exact prefix compensation

Every transpose mass is the actual forward indicator tap of the
complete old allowed block. This module keeps the exact sum over
physical indices 0–12, as well as all four later nonterminal terms
at s,r,q,p. Its terminal term is removed only by the actual row
zero supplied to the theorem. No premise removes earlier allowed
members. The normalized late terms use their checked individual
b_i*y_i factors; the early numerator is divided only by the
actual signed total block weight, never by individual earlier b.

Strictness makes the original indicator tap at physical origin
zero. It also makes the tap zero at and before the actual minimum
of its whole original allowed block. The latter does not choose
an observed witness as minimum when an earlier same-label peer
exists. For numeric zero the origin can belong to the full block
even if it is raw.

This transport is not a contradiction for any earlier reused
class. Its exact original residual binding is separate.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv lists the exact earlier public sources. With
their objects and Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightEarlierTransport.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightEarlierTransport.lean

All five printed endpoints use [propext, Classical.choice, Quot.sound].
Worker elapsed 2.451 s; only harmless sequence-focus lint.
