# The actual exceptional ERK12 shift-one prefix is unmarked

Use the original strict `Fin 18` tableau with ordinary
`HasOrder 12` and actual \(f_6=7\), over a characteristic-zero
field. Write \(Y_i=1-c_i\), \(\beta=bA\), and
\(h=2(bY)A-bY^2\). The
[protected-successor dichotomy](../erk12-eighteen-native-protected-successors/README.md)
proved that if the original \(\beta_{17}\) vanishes then the
literal first sixteen rows carry genuine shift-one rooted order
eleven, with precisely the restricted \(\beta\). Here we identify
the actual first seed of that exceptional prefix.

Original sharp reverse room earns \(bA=bY\), so the weighted first
defect \(D_1^{\beta}=2\beta A-\beta Y\) equals the original \(h\),
not an unrelated adjoint. The literal final \(\beta_{18}\) is
identically zero by strictness, hence both cut \(\beta\)-slots are
zero, and strict transpose chronology makes both corresponding
\(h\)-slots zero as well. The prefix reflected clock is exactly
the original physical reflected clock there. Each seed then
restricts as the same diagonal and transpose contractions, whose
omitted terms have zero weight.

Consequently the weighted first seed on the literal prefix is
the restriction of \(h\). It has precisely the same numerical
active labels as the full sharp \(h\), possibly including zero
and allowing repeated physical labels. The
[exact sharp reverse band](../erk12-eighteen-native-sharp-reverse-band/README.md)
has at least five such labels. Thus the prefix seed is genuinely
nonzero and the exceptional prefix is the **unmarked** weighted
branch. No weighted stage floor has been used here, and no one
assumes ordinary order for the restricted row.

The logical remainder for original protected successors is
narrower than a global `NoBetaElevenWidthSixteen`: treat the
actual shift-one width-sixteen branch with at least five active
weighted first-seed labels. Exact five labels use the paid fixed
cutoff; at least six labels use the actual wider clock spread
and unmarked single-detector reweighting. No proof of those
exits, or of full width-eighteen obstruction, is claimed here.

## Replay

Direct public imports: `ERK12WidthEighteenProtectedSuccessors`
and `RKCert.ReviewedNative.ERKWeightedNativeMoments`. Follow the
protected packet and sharp reverse band for prerequisite builds.

    lean -j1 -M2200 -o ERK12WidthEighteenUnmarkedBetaPrefix.olean ERK12WidthEighteenUnmarkedBetaPrefix.lean

Verified without diagnostics in 9.1 seconds on pinned Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The three printed
theorems use just `propext`, `Classical.choice` and
`Quot.sound`. No compiler leaves or external provider.
