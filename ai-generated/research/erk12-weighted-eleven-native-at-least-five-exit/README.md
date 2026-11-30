# Native shift-one width-sixteen exclusion with at least five seed labels

For actual strict `Fin 16` and `HasBetaOrder 1 r` with
\(r\ge11\), the weight-one first seed \(2bA-bY\) cannot have
at least five distinct active numerical clocks. Physical
repeated labels and zero clocks are not removed.

Exactly five is the separate [fixed-five cutoff](../erk12-weighted-eleven-native-fixed-five/README.md).
With six or more, the actual
[unmarked detector](../erk12-weighted-eleven-native-unmarked-detector/README.md)
constructs the length-five Newton frame. The exact
[weighted equality frame](../erk12-weighted-eleven-native-equality-frame/README.md)
earns the genuine final nonzero weight and nonzero reflected
clock in its unmarked branch. The full fourth-tap theorem
earns the literal penultimate read zero on its initial late
column, regardless of top visibility.
Together these satisfy the
[weighted-nine exit](../erk12-weighted-eleven-native-newton-exit-core/README.md)
with no additional tableau hypotheses.

This is a narrower theorem than a global shift-one
width-sixteen floor: a general weighted row with fewer
active first-seed labels, including a marked zero first
seed, is not covered by this result.

## Replay

Direct public imports are `ERK12BetaOneUnmarkedDetector`
and `ERK12BetaOneNewtonExitCore`. With their compiled outputs
and pinned Mathlib on LEAN_PATH:

    lean -j1 -M2200 -o ERK12BetaOneWideExit.olean ERK12BetaOneWideExit.lean

Verified without diagnostics in 10.6 seconds on pinned Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Both endpoints use only `propext`, `Classical.choice` and
`Quot.sound`.
