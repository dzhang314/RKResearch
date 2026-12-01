# Literal allowed-block indicator and five-tail transpose transport

The sum of an original transpose row over a complete allowed
clock block is the exact row pairing with the forward tap of
that same block's indicator. This first equality knows no cutoff.

If the whole block lies in physical nonterminal slots 13–16,
actual strictness removes all forward reads through 13. The
stated row's terminal entry independently vanishes, so the
transpose block mass is precisely the three actual donor terms
at r=14,q=15,p=16. If the whole block lies instead in 14–16,
the r forward block tap is also literally zero. No earlier
allowed representative can be silently erased: the full original
allowed block containment is an explicit premise in both results.
This does not claim any original chronological cut.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv lists the direct published source. With exact
cached predecessor and Mathlib available on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightFiveTailTransport.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightFiveTailTransport.lean

All three printed endpoints use [propext, Classical.choice, Quot.sound].
Worker wall 1.663 s; nonlogical tactic-sequencing lints only.
