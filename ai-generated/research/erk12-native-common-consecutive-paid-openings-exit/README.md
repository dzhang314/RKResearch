# Two actual paid fixed-model openings cannot share the same hull

The first forward primitive room has a constant and two free
axes, with its actual output affine plus one free axis. The
second advances a constant and that last free axis into the
full affine room. The exact carried-free dimension equality
earns three particular inverse reads: the free output axis
from the first transition, and weighted 1, X from the second.
The exact fixed inverse-cardinal profile and nonconstant
second inverse pole then contradict these paid reads.

Endpoint: `fixed_two_consecutive_paid_openings_false`.
Direct public imports: `ERK12NativeLiteralFreeScalarSurjection`,
`ERK12NativeCommonConsecutiveOpeningsPoleExit`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct -j1 1.584 s.
Only propext, Classical.choice, Quot.sound.
