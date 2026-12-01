# Actual primitive three-to-five ray chain

For any genuine original step-three row v outside the allowed
dual L in the literal exact-eight entirely raw minimum chart,
the complete P3 is L plus v. Its first clock advance is outside
that rank-four sum: otherwise it would be a forbidden invariant
four-plane in the actual E6 annihilator. The first advance
fills P4, which is the true E6 annihilator of rank five.
The second advance is outside it by genuine clock noninvariance.
Together these three original left rows and L fill P5 at rank six.

The exact P5 is the annihilator of E5 with the actual last-active
coordinate adjoined. Its rank follows from the checked terminal
cap and the new advances; no higher grade scalar separation,
reduced ordinary order, or cut-11 exclusion is asserted.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With the exact Cut11Ranks object and Mathlib on LEAN_PATH:

    set -e
    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    f=ERK12WidthEighteenMinimumLiteralRawEightCut11RayBand
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$f.olean" "$f.lean"

For a fresh two-step stage, CHAIN.tsv records Cut11Ranks then
RayBand, and PUBLIC_DEPS.tsv pins the earlier source boundary
of Cut11Ranks. Both printed endpoints are standard-only
[propext, Classical.choice, Quot.sound]. Worker time 4.951s.
