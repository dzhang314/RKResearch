# Exact cardinal budget for ordered physical clock rows

For any linearly ordered physical row set, each distinct label has
exactly one first occurrence. The count of distinct labels plus the
count of actual later occurrences equals the total physical row
count. With no three ordered rows at one clock, the label map is
injective on the set of later occurrences. Thus the latter count can
also be used for a distinct-clock budget, without replacing the
original tableau by one row per clock.

Compile ERKNativeLiteralClockBudget after the already published
ERKNativeFirstTwoCompletions, on pinned Lean 4.36.0 / Mathlib
fc4f59e (-j1). Worker 1.27s; both exported axiom lists exactly
propext, Classical.choice, Quot.sound.
