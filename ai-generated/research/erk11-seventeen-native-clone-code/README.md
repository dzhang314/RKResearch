# Literal low seventh row and two strict clone rows: stock code checks

The [real 17-stage construction](../erk11-seventeen-double-real/README.md)
uses two causal interpolating clone rows at new clocks \(x=1/2\) and
\(y\). This packet checks their literal program geometry on the same
5,993-register physical coefficient program. It complements the
[high clock decoder packet](../erk11-seventeen-native-clock-mesh/README.md).
These checks do not assume that literal row clocks have already
been transported into the high-level real proofs.

* LowTailCode.lean derives its two original incoming expressions
  by a direct AST read of the unchanged model.py. It checks all
  six strict incoming coefficients of the actual globally scaled
  seventh row against the actual rational affine mixture of the
  two source rows. The separate low7_mixed_clock theorem in the
  preceding packet is the exact algebraic row-sum identity once
  those source operations have been interpreted.
* CloneClockCode.lean checks the ordinary cardinal-evaluation
  interpolation at each old scalar node for both fresh clones,
  including the two *equal half* lifted coefficients on the
  actual doubled clock and the true rough zero coordinates.
  There are 14 and 15 old interpolation reads. The first
  barycentric row is checked on all 14 actual coordinates. The
  second null row is literally the negative first interpolation
  row followed by its new unit entry. The true signed output
  target has not been substituted for either null row.
* The final gates bind **all 29 strict incoming entries** of the
  two actual appended rows to the causal sums of the previously
  checked interpolation row against the old physical columns,
  plus the corresponding literal scalar multiple of the old
  null. Old source rows are not reordered, and a missing strict
  donor tap is not recovered by adjacent numerical-time equality.

Verification used stock Lean 4.36.0 against the published typed
CardCode lookup and the checked ClockMeshCode data. Printed
proof axioms are either none or only propext. Regenerate with
make_low7.py and make_clones.py in a private scratch copy of
these and the linked source/physical packets; the latter uses
the unchanged physical generator. The new arithmetic reference
checks are independent of the untrusted data generator.

The analytic cardinal identity, the actual new stage clock
equalities, the shifted rooted staircase and the ordinary
order theorem must still be connected through the real semantic
proofs. No pinned Mathlib slot was used for this packet.

