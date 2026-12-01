# Actual cut-11 primitive rank four and literal grade-seven clock tightness

In the strict characteristic-zero original Fin18 HasOrder12,
literal last-active E6 axis, minimum pure-six rank, entirely
raw F6 and exactly eight internal raw chart, use the actual
third measured nonzero living row at zero-based cut 11.

The two original fresh pools cannot both be quiet for step
three, so a genuine step-three row lies outside L. With the
independently checked unconditional P2 subset L and rank P2=2,
if P3 were rank at most three its L intersection would equal
P2. Because L is invariant and the paid first clock advance
of P2 lies in P3, P2 would then be invariant. Native Hermite
gain from an invariant P2 would force at least two more
ranks, contradiction. Hence P3 has rank four.

P3 is inside the original E7 annihilator. Independently the
clock extension of E6 strictly grows because its original
annihilator is not clock-invariant. The exact ranks give
E7 = E6 + Y E6 of rank 14 and P3 = Ann(E7). No degree-seven
scalar separation, reduced ordinary order, or cut-11
contradiction is asserted.

## Replay

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With PUBLIC_DEPS.tsv exact boundary objects and Mathlib on LEAN_PATH:

    set -e
    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    m=ERK12WidthEighteenMinimumLiteralRawEightCut11Ranks
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean"

All three printed endpoints use [propext, Classical.choice,
Quot.sound]. Worker elapsed 4.917s, with no lints.
