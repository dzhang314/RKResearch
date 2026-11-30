# A shift-one output has a genuine positive late tap

Let a literal strict explicit tableau over a characteristic-zero field
have `HasBetaOrder 1 r` with \(r\ge11\) and at least ten stages.
There exists an actual grade-five numerical vector \(v\in E_5\)
that is zero on the first ten physical rows and has
\(bA^kv\ne0\) for some \(1\le k\le5\).
This does not assume the output row is ordinary exact, and it obtains
the numerical vector itself, not just a scalar functional of its model.

Suppose all five positive taps killed the actual late kernel.
A grade-five scalar alias on the ten-row prefix is compared to an
actual pure lift from the complete tableau, since strict prefix
restriction preserves the pure generator space. The difference is
a true numerical grade-five vector supported after those ten rows.
The literal original origin first fixes the model constant to zero.

The zero read on each positive tap gives one scalar shift
\(2,\dots,6\) test. The strict cost of the largest tap is tree
size \(6\) plus five unary steps, at most \(11\).
The [generic shift-to-clock identity](../erk12-weighted-eleven-native-words/README.md)
converts the five shift tests to the anchored shift-two Gram
tests in the [weighted midpoint](../erk12-weighted-eleven-native-midpoint/README.md).
Thus the prefix is genuinely separated, including the entire pure
lift. The weight-free grade-five surplus and its six polynomial
coordinates would then require eleven real coordinate dimensions
in ten physical rows, a contradiction.

The proof is independent of the weighted width-sixteen equality
frame, though it applies there directly. In particular it does not
presume that the fifth tap is the visible one or that the fourth
tap vanishes. That requires the separate budget-five chronology.
This result alone is not the weight-one width-sixteen exclusion.

## Replay

Build `ERK12BetaElevenGramData`, `ERK12BetaElevenMidpoint`
and `ERK12BetaWeightedWords` first. The direct public imports here
are the last two. With their output roots and pinned project and
Mathlib packages on LEAN_PATH, run:

    lean -j1 -M2200 -o ERK12BetaElevenLateTap.olean ERK12BetaElevenLateTap.lean

Verified in 7.8 seconds on Lean 4.36.0 compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Compiler reported only
an unused CharZero binder in one private prefix helper. All
three printed theorems have just `propext`, `Classical.choice`
and `Quot.sound`, without compiler-dependent arithmetic.
