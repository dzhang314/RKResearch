# Three paid inverse reads force the fixed inverse-cardinal weight

For two distinct actual opened labels, the three specified inverse
read tests and their old constant/free shapes force the candidate
weight to be proportional to the exact fixed inverse-cardinal
derivative at all four positions off the last free label.
The true degree-four inverse commutator has nonzero top correction:
if zero, a degree-four anchored input would vanish at all four
other fixed values and the origin. The exact affine comparison
uses three labels off both openings to identify its continuation
to the fourth. No ordinary inverse method or sign assumption is used.

Endpoint: `consecutive_paid_inverse_reads_force_cardinal_profile`.
Direct public imports: `ERK12NativeCommonPaidInverseClockCommute`,
`ERK12NativeCommonUnshiftedFreePole`, `ERK12NativeCommonClockDeflation`,
`ERKNativeAnchoredFixedProfilePole`, `ERK12NativeOneFreeLinearJacobiRead`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct -j1 2.220 s.
Only propext, Classical.choice, Quot.sound.
