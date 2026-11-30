# Fixed-five weighted seed labels fail at the original row eleven

At shift one and effective order at least eleven on literal
strict `Fin 16`, the
[weighted spread](../erk12-weighted-eleven-native-unmarked-spread/README.md)
identifies \(E_5\) as clock stable when the true weighted first
seed uses exactly five active numerical labels. This packet
excludes that exact count, independently of wider clock
chronology.

A reusable stronger input is any true \(v\in E_5\) vanishing
on the first ten physical rows whose separate clock parts
also belong to \(E_5\). At a nonzero numeric clock, a part
with nonzero weighted charge \(b\,v_{\rm part}\) must have a
nonzero fifth tap by the exact paid rising factor. Strictness
then forces that part to read nonzero at original row eleven:
if it were zero there too, five strict advances would cut
the entire literal sixteen-row output. Thus at most one
nonzero clock can contribute to positive moments. The
[genuine fourth-tap zero](../erk12-weighted-eleven-native-full-fourth-tap/README.md)
kills the possible charge. No sign or positivity on
the physical weights is used, and all zero clock labels are
retained separately (they do not enter positive moments).

The five true positive taps of every such \(v\) vanish. If \(E_5\)
were stable, every late vector would meet the hypothesis on
clock parts, contradicting the
[earned positive late tap](../erk12-weighted-eleven-native-late-tap/README.md).
This proves both the fixed-bank cutoff and the exact-five
label exclusion. It neither claims to exclude the wider
branch nor invokes ordinary order of the weighted tableau.

## Replay

Direct public imports: `ERK12BetaOneUnmarkedSpread`,
`ERK12BetaBudgetFiveComplete` and
`RKCert.ReviewedNative.ERK11ClockCharge`.

    lean -j1 -M2200 -o ERK12BetaOneFixedFiveCutoff.olean ERK12BetaOneFixedFiveCutoff.lean

Verified in 13.4 seconds on Lean 4.36.0 compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The only diagnostic was
a simp-name deprecation. All four printed theorems use just
`propext`, `Classical.choice` and `Quot.sound`.
