# Strict SDIRK7: complete native all-live width-eight exclusion

`RKResearch.Certified.Graded.SDIRKSeven.Border.no_actual_all_live_width_eight`
excludes an original ordinary order-at-least-seven lower-triangular
\(8\times8\) Runge–Kutta tableau over a characteristic-zero field,
with a common nonzero diagonal and **all eight output weights nonzero**.
There are no near-tap, first-spacing, clock-collision, sign,
quadratic visibility or seed guards in the theorem. It does not cover
any zero weight. In particular, it is not the unreduced native
width-eight floor and does not use padding to claim a smaller width.
The unrestricted mathematical theorem is separate.

## Raw physical phase dispatch

`SDIRKSevenAllLiveEight` splits the original (A_{2,1}) and
(A_{6,5}), in zero-based indices, not normalized taps that might
accidentally disappear through a vanishing denominator. The forward
normalized value is (A_{2,1}/\gamma\); nonzero follows from the
raw value and (gamma\ne0\). The normalized rear tap is
(A_{6,5}b_6/(\gamma b_5)), so the proof explicitly uses both
(b_5\ne0\) and (b_6\ne0\) when the raw value is nonzero. The
first live weight earns quadratic visibility for each mixed chart.

- Z/Z uses `no_actual_ZZ` on the two literal vanishing entries.
- Z/A and A/Z use the original-order mixed endpoints, each of
  which separately covers all-distinct and genuinely repeated
  literal clock masks, including exceptional strides. No reflected
  ordinary order is assumed.
- A/A uses the full-spacing native endpoint, including the four
  doubly exceptional corners and both orientations of exactly one
  exceptional gap.

## Compiler boundary and replay

`no_actual_all_live_width_eight_of_replays` takes the exact finite
replay inputs explicitly. It has only `propext`, `Classical.choice`,
and `Quot.sound`. `SDIRKSevenAllLiveEightCompiled` also supplies all
replay inputs. Its only additional axioms are 42 isolated exact
arithmetic `native_decide` leaves: 40 A/A, one all-distinct mixed,
and one repeated mixed. There is no new large arithmetic program in
this packet. See `axiom-receipt.txt` for the full checked list.

Build all predecessors in the [release order](../strict-sdirk7-native-aa-one-exceptional-lift/DEPENDENCIES.md),
include their Lean outputs on `LEAN_PATH`, then run the following in
a new destination directory (put it on `LEAN_PATH` as well):

```sh
sha256sum -c manifest.sha256
lean -j1 -M2200 -o "$out/SDIRKSevenAllLiveEight.olean" SDIRKSevenAllLiveEight.lean
lean -j1 -M2200 -o "$out/SDIRKSevenAllLiveEightCompiled.olean" SDIRKSevenAllLiveEightCompiled.lean
```

Both modules passed direct serial checks on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with warm import/proof
wall times 2.88 and 1.70 seconds. This requires the pinned
`Mathlib.Algebra.Field.ZMod` and `Mathlib.Algebra.QuadraticAlgebra.Defs`
objects together, as well as both mixed exact leaves. The four
stock-release reports are for the separate finite predecessor
programs; these two Mathlib modules are not a stock replay.
