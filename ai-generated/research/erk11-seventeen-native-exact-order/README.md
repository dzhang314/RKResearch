# Kernel-checked exact ordinary order eleven on the literal real 17-stage tableau

The final reviewed theorem is

```lean
ERKPhysical.BetaTables.exactOrdinary17_11 :
  RKResearch.HasOrder 11 ERKPhysical.A ERKPhysical.b ∧
    ¬ RKResearch.HasOrder 12 ERKPhysical.A ERKPhysical.b
```

There are no conditional order hypotheses. This is the same strict, literal
real tableau as the certified eight-equation algebraic construction in
`erk11-seventeen-double-real`; `A` and `b` use the existing exact real root
and physically checked register program. The strict triangularity and size
twelve bush counterexample are the previous literal physical theorems. The
new result does not claim rational coefficients or a new lower bound.

## Exact last paid argument

* `BetaCloneBary` links each actual new atom-minus-pick row to the compact
  barycentric readout on its own enlarged, distinct clock list and gives its
  exact physical clock action. The two roots inserted at x and y are
  different, and neither is substituted for a genuine u carrier.
* `BetaNodalMass` proves a fresh scalar mass times the old nodal value
  equals the exact beta moment of that old polynomial, at the paid cutoff.
* `BetaPairRead` extracts the literal U column of the first three already
  checked donor adjoints. Its only nonzero source is the *actual* V row,
  and its two post-rows stay distinct at the repeated clock. This supplies
  the genuine repeated-site equality, not a symbolic extra residual.
* `BetaEtaDirectCode`, `BetaEtaValues`, and `BetaEtaRead` interpret both
  exact register divisions, with the guarded nonzero first-shift masses.
  `PairMonicCleared` and `BetaSecondaryEta` give the independent second
  x payment: using the three actual repeated-U column adjoints, the signed
  split recurrence and the paid Jacobi factor, they prove
  `etaRead 0 * alphaβ 0 2 = qβ 0 3 13`.
* `BetaLeafPhysical` converts the unscaled leaf-complement identities to
  the actual scaled theta, Delta_x and Delta_y rows, with tested nonzero
  factors. `BetaCloneAdjoint` then proves the three new unaries on all actual
  normalized rooted inputs using the exact adjacent rank-one update.
* `ActiveStairInterface` restricts only genuinely supported readout rows.
  Its profiles remain the literal full A profiles, so no rough matrix source
  column is dropped. `ActualExact17` applies the already independent portable
  staircase to the fully attached arrays. The resulting actual 14, 15, 16
  weighted credits are 1/2/3 through eight, 1/2 through nine, and first shift
  through ten respectively. `actualShiftedTen` binds the last row to the raw
  physical p and the reviewed normalized FiniteRootedTree profile; the
  earlier ordinarily paid scalar and quadratic endpoint then closes all
  genuine order conditions at eleven.

The finite cards and arithmetic guards use the stock kernel receipts; no
numerical replay is used as a substitute for exact vanishing. Each of the
three exported conclusions in `ActualExact17` depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Rebuild

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Put the original endpoint/root/physical dependencies and the prior native
ERK11 packets including `NativeOriginalWindow14` on LEAN_PATH. Then build
these files in this order:

```
BetaEtaDirectCode PairMonicCleared
BetaCloneBary BetaNodalMass BetaPairRead
BetaEtaValues BetaEtaRead BetaSecondaryEta
BetaLeafPhysical BetaCloneAdjoint ActiveStairInterface ActualExact17
```

The first two are stock modules. The cleared product proof
`PairMonicCleared` also passed stock 4.34.1, 4.35.0 and 4.37.0-rc1.
An isolated invocation for each file (`lean -j1 -M4170` for the real
modules) avoids repetition of tape expansion. Benign tactic linter notices
in `BetaPairRead` and `BetaSecondaryEta` do not affect the kernel proof.
