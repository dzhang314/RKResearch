# Full native fourth-tap vanishing, independent of top visibility

For the literal strict `Fin 16` tableau over a characteristic-zero
field satisfying `HasBetaOrder m r` through \(r\ge11\), take a
genuine numerical \(v\in E_5\) with all first ten physical reads
zero. With nonzero final physical weight, this module proves
\(bA^4v=0\). It does not assume anything about \(bA^5v\).

The true zero-top and visible-top branches are the separate
[NoTop](../erk12-weighted-eleven-native-no-top/README.md) and
[visible certificates](../erk12-weighted-eleven-native-visible-top/README.md).
The proof charges all exposed rooted words at effective order eleven.
For shift one the
[actual width-sixteen frame](../erk12-weighted-eleven-native-equality-frame/README.md)
earns the final nonzero coefficient, so the actual fourth-tap
gate has no coefficient or visibility guard beyond genuine
strict order, width, grade and literal late support.

Neither the wide-label detector nor the weighted width-sixteen
exclusion is asserted by this module.

## Replay

Direct public imports: `ERK12BetaBudgetFiveVisible` and
`ERK12BetaElevenNoTop`. Install those two compiled outputs and
their repeated public prerequisites on LEAN_PATH.

    lean -j1 -M2200 -o ERK12BetaBudgetFiveComplete.olean ERK12BetaBudgetFiveComplete.lean

Verified without diagnostics in 10.4 seconds on pinned Lean 4.36.0,
compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Both printed endpoints use
only `propext`, `Classical.choice` and `Quot.sound`.
