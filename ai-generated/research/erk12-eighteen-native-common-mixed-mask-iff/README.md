# Exact original mixed masks with a shared-deflated numerator

At any literal input/output prefix, all original clock block matches
hold exactly when the same normalized polynomial vanishes on the
measured residual set B and every nonfree fixed scalar read is its
calibrated coefficient times that polynomial. At an unbegun common
clock both original features clear; at an open clock the actual
transverse tie is tested; at a completed clock both coefficients
must vanish. Ordinary foreign poles are still handled by the
literal ordinary mask, not by assumed distinct physical rows.

This is an algebraic/mask equivalence for the original delayed
relation, not a rank assumption or early choice of normalized
polynomial. Degree-bounded physical input realization is separate.

Direct public imports: `ERK12WidthEighteenCommonOrdinaryRead`,
`ERK12NativeCommonTieNormalization`, `ERKNativeCommonTwoEventClock`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.936 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
