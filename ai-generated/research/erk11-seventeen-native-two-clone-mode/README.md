# Actual real rooted primitive modes after both clones

This kernel-checked packet extends the exact old first-fourteen physical rooted
mode to the appended x and y rows of the **same** literal 17-stage tableau.
It uses the reviewed FiniteRootedTree / normalized elementary-weight adapter
and the existing exact real root, not an approximate tableau.

* `CloneModePreamble`: transfers actual small rooted primitives to honest
  actual normalized profiles through size five, and proves exact eligibility
  for the regular compact-pool input indices.
* `CloneModePoolSmall`: uses the already checked physical clock attachment
  to identify each old distinct interpolation node, including the x node in
  the eight-to-nine extension. Proof at the physically repeated u aligns
  both inputs with their shared clock before averaging.
* `CloneModePool`: fixes literal U/V indices 12/13 (zero-based), and uses
  their actual opposite nonzero leakage signs. The averaged compact primitive
  is evaluation of the true polynomial X^n + amplitude(t) G for every child
  t through size five. No assertion that the actual U/V rows are equal.
* `CloneModeNull`: exact theta annihilation through size five by the
  barycentric identity, exact Delta_x annihilation through size five by
  physical atom-minus-pick interpolation, and degree-at-most-five
  own-mode reproduction at each clone. The theta cutoff is available as
  `cutoffTheta` for subsequent primitive/polynomial read closure.
* `CloneModeClosure`: applies both literal all-column clone rows
  chronologically. `throughY`, `literalOldSmall` and `literalOldMode` now
  give the real rooted data on all eligible stages before the endpoint.

The final theorem `exact_order11_from_shifted` asks only for the actual
`NativeOrdinary.ShiftedTen` weighted rooted moment condition and concludes
reviewed `HasOrder 11 A b ∧ ¬ HasOrder 12 A b`. This packet does not claim
that the remaining shifted weighted condition is proved.

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
all five leaves pass in dependency order as listed above with the existing
root/physical/endpoint/head imports on LEAN_PATH. The advertised endpoint
and actual modes use only propext, Classical.choice and Quot.sound.
No compiler artifacts are part of the packet.
