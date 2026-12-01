# Actual original two-fresh no-step-two block contradiction

For strict original Fin18 HasOrder 12 over a characteristic-zero
field, with pure F6 rank six, a genuine last-active E6 axis,
entirely raw F6, and exactly eight original internal raw rows,
assume the actual primitive step two lies in the allowed dual L.
Allowed includes physical origin even if its weight is zero.
Select two distinct nonunit clocks with nonzero actual signed
ordinary weights on their entire allowed blocks. The first
complete block must lie in nonterminal indices 13–16; the
second complete block must contain r=14 and lie in 14–16.

The original tableau independently pays the nonzero pointwise
b_i*y_i denominators, the actual terminal y/h/G zeros, all
three normalized reflected-seed moments, and the selected
r-peer weight ratios. The native four-tail compensation lemma
provides the nonzero K=A-transpose-square-h mass at the second
block; the rank-one step-three quotient supplies its exact
cross product with the quartic seed. No clock invariance of
the proper rank-four sum is asserted, and no step-four output
is assumed. The standalone corrected moment calculation
forces the two reflected clocks to coincide, contradicting the
original distinct clock premise.

This actual theorem assumes the stated two full block masks, not
any truncation of a reused earlier class. It does not assert that
a particular cut supplies them, or exclude the chart with a step
two row outside L.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
CHAIN.tsv lists all six exact ordered preparation sources.
The original published import boundary is listed in each sibling
packet. With their exact objects and pinned Mathlib on LEAN_PATH,
the final standalone cold command is:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightNoStepTwoBlocks.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightNoStepTwoBlocks.lean

The endpoint prints only [propext, Classical.choice, Quot.sound].
Worker wall 1.932 s.
