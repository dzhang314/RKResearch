# Exact two-clock count and common tests at original physical cuts

For each cut n, the literal eight-row exterior bank is filtered by
original physical index less than n. The sum of its true common
opening and ordinary-or-completing residual label counts is exactly
the cardinal of this filtered bank. At original cut 12 the sum is
eight, not just a rank lower estimate.

On a true common fibre, opening membership is equivalent to detecting
its head, and residual membership to detecting its calibrated
constant-minus-head read. The first actual raw row and later living
row retain their original locations. Ordinary labels and the numeric
zero peer are treated in a separate adapter.

Pinned Lean 4.36.0 / Mathlib fc4f59e -j1 direct order:
1. ERK12WidthEighteenMinimumLiteralSplitCount, after exact
   ERK12WidthEighteenMinimumDistinctNonzeroPrefix and
   ERKNativeLiteralSplitEventCount.
2. ERK12WidthEighteenMinimumLiteralCommonEventTests, after (1) and
   exact ERK12WidthEighteenMinimumCommonBeforeFixedLiving.

Worker 2.71s/1.34s, axioms exactly propext, Classical.choice,
Quot.sound. This is the physical event ledger; not a nonzero-Q exit.
