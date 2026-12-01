# Affine two-pole certificate without Taylor imports

After clearing the exact multiplier and comparing its constant
and clock tests on the four actual fixed labels, the old
interpolation identifies a degree-three polynomial law.
The endpoint factors are genuinely distinct. At each pole,
evaluate this law to force the shift to that label. If the
nonzero affine factor vanishes there, divide its exact single
linear factor before evaluating; the coefficient is 3 rather
than 2 and remains nonzero. Thus both distinct labels would
have to be the same shift. No approximation, finite-field
transfer, characteristic positive inference, compiler axiom,
Taylor theorem, or extra Mathlib package restore is used.

AffineTwoPoleLowDegree contains the new field-generic cancellation
proof. OneFreeLinearPoleLowDegree and OneFreeLinearForwardLowDegree
reuse the prior published degree-three interpolation and inverse
read reductions, with their names and final proof dispatch
changed to the new direct certificate. The older published
proofs themselves are unchanged.

Pinned Lean 4.36.0 / Mathlib fc4f59e, direct -j1 order:
1. ERK12NativeAffineTwoPoleLowDegree (only existing Mathlib).
2. ERK12NativeOneFreeLinearPoleLowDegree after (1) and exact
   public ERKNativeFinitePolynomialMultiplier.
3. ERK12NativeOneFreeLinearForwardLowDegree after (2) and exact
   public AnchoredOneFreeShiftSurjection and
   OneFreeLinearCardinalMultiplier (hashes in PUBLIC_P1_BOOTSTRAP.tsv
   after the previous consecutive-opening dependencies).

Worker 3.42s/2.35s/2.57s. All reported axiom lists exactly
propext, Classical.choice, Quot.sound. Original tableau binding
is deliberately in its own packet.
