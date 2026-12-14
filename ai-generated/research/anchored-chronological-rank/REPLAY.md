### Augmented cut: exact prefix balance

Checked the standalone module and its typed consumer with
`lean -M2048 -j1 -DwarningAsError=true`, in that order:

| Lean | Mathlib commit | Module | Typed audit |
|---|---|---|---|
| 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` | pass | pass |
| 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | pass | pass |

The audit instantiates the abstract readout and the entire initial-segment
formula on `Fin n` for every gap e ≤ a ≤ n. All four exported proofs
report only `propext`, `Classical.choice`, and `Quot.sound`.
This checks the cut identity, not the subsequent block packing or
Runge–Kutta stage counts. A separate 4.36.0 `leanchecker` replay stopped
at the 1.75 GiB memory cap; no separate 4.34.1 replay was attempted.

SHA-256 of the checked [module](../../lean/RKCert/ReviewedNative/Chronological/AugmentedCut.lean) and [typed audit](AuditAugmentedCut.lean):

```
651df4f4ec8fe2a6f212a65ce5c5d4d070d47c3866bf485f0e4dabaea8db371e  RKCert/ReviewedNative/Chronological/AugmentedCut.lean
7707aaf69bb7963fe308ebcb6d3bd13433fc7aacb36f340c3c03a19a83ffeaa3  AuditAugmentedCut.lean
```
