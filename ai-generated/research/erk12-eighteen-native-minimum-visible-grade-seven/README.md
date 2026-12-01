# Actual minimum-grade-seven clock spread under quartic visibility

When the actual one-head core and head lie in F4, the nonzero weighted
quintic line is already terminal-visible from an original quartic.
Any such quartic spans that same weighted line. The independent paid
hP2 band and weighted quartic line bound the original E7 rank by 14.
E6 has rank 13 and is not clock invariant: otherwise its terminal-zero
four-mark h-band would be invariant under the reflected clock, making
its rank-five next band equal to itself. Thus E7 is exactly E6 + C E6
of rank 14, with no projected tableau order.

Pinned direct order (Lean 4.36.0 / Mathlib fc4f59e):
1. ERK12WidthEighteenMinimumVisibleQuarticTerminal, existing public
   MinimumAlignedDelayed, MinimumDelayedVisibleKernel, MinimumLiveHead.
2. ERK12WidthEighteenMinimumVisibleGradeSeven, above plus the public
   MinimumRawQuinticBand.

Worker 1.33 s and 1.88 s with one thread. Only propext, Classical.choice,
Quot.sound. Benign unused-section variable warnings. This is an actual
grade geometry conclusion, not a width exclusion.
