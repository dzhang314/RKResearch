# Independent cold replay

On 2026-11-30 the source runner rebuilt all 273 modules (248 released
research modules and 25 published dependencies) in a new output directory,
starting from public commit `3975ccbf806b54f57e6abd7d2cd1a2b057f3173c`.
The run used Lean 4.36.0, the pinned Mathlib revision, and the two additional
Mathlib objects listed in `release.json`. It did not reuse experimental
research objects.

Lean reported only `propext`, `Classical.choice`, and `Quot.sound`
for `no_actual_all_live_width_eight_of_replays`, which takes the exact
arithmetic receipts as hypotheses. The assembled
`no_actual_all_live_width_eight` theorem removes those hypotheses with
the 42 isolated `native_decide` leaves and therefore depends on the compiler
trust boundary for those leaves. Both theorems assume that all eight
output weights are nonzero. This replay verifies neither zero-weight cases
nor a full build on other Lean versions.
