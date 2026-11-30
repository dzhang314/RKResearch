# The true weighted detector occupies each literal late row

For the original strict `Fin 16` tableau with
`HasBetaOrder 1 r`, \(11\le r\), over a characteristic-zero
field, let \(h=2bA-bY\) be its genuine weighted first seed.
With at least five active numerical \(h\)-labels, the exact
annihilator at grade five is \(hP_4(Y)\).

Choose the actual [positive late vector](../erk12-weighted-eleven-native-late-tap/README.md).
If its separate detector charges were all zero, each actual
clock part would itself obey the five \(hP_4\) tests, so each
would be a genuine grade-five vector. The
[paid one-row clock-part cutoff](../erk12-weighted-eleven-native-fixed-five/README.md)
would then kill every positive tap, contradicting the chosen
literal read. The detector tests include clock zero.

The nonempty detector charge vector has five exact zero
moments. At least six distinct numeric charges are therefore
needed. The late vector vanishes on physical rows 1 through
10, leaving only six literal positions. Every one of rows
11 through 16 consequently has both \(h_i\ne0\) and a
nonzero read of the late vector, and the six original clocks
are distinct. No sign or support simplification is assumed.

On the wider branch (at least six active first-seed labels),
the [actual unmarked chart](../erk12-weighted-eleven-native-unmarked-chart/README.md)
and those bona fide six detectors give a
`NativeNewtonFrame` of length five. Its original coefficient
row is the weighted \(b\) itself; no additional terminal vector
is involved. This is a structural frame, not yet the paid
stopped/live reweighting exclusion.

## Replay

Direct public imports:
`ERK12BetaOneUnmarkedChart`,
`ERK12BetaOneFixedFiveCutoff` and
`RKCert.ReviewedNative.ERK11NativeNewtonFrame`.
Compile the cited predecessors if needed, put their output roots
and pinned Mathlib on LEAN_PATH, and run:

    lean -j1 -M2200 -o ERK12BetaOneUnmarkedDetector.olean ERK12BetaOneUnmarkedDetector.lean

Verified without diagnostics in 12.3 seconds on Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Both printed endpoints use only `propext`, `Classical.choice`
and `Quot.sound`.
