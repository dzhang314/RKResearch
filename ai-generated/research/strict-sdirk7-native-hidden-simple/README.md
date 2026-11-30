# Native strict SDIRK7 hidden cubic head and rear Z/G exclusions

At width eight, assume ordinary \(\mathrm{HasOrder}\ 7\), lower
triangularity and one common nonzero diagonal \(\gamma\). All field
variables are characteristic zero. Imports use the pinned native
RKResearch/Mathlib environment for tableau statements, and the small
algebraic leaf is independent of that environment.

1. A cubic-pure third literal stage forces front A, nonzero
   \(\kappa(u)\), and \(4u^3-12u^2+3u+2=0\).
   The zero-edge phase is excluded by the literal strict advance,
   not by pretending that a zero seed would imply nonzero seed.
2. Cubic clock stability confines every cubic defect to the two
   literal head clocks. Hence the third stage is pure. The fourth
   is not a clone of either of the first two: the actual row sum,
   scaled quadratic seed, seed-clock relation and mixed cubic read
   force actual tap equality, not merely equal clocks. The exact
   scalar coefficient determinants are bounded by integer Bézout
   receipts (constants \(12\), \(8736\)).
3. Two cubic-pure physical rows (third and fourth) give the fourth
   normalized clock \(a\) as a root of
   \[
   q_u(a)=(2u^2-4u-1)a^2+(-12u^2+21u+6)a+6u^2-9u-3.
   \]
   The proof uses actual polynomial primitive reads on W and U;
   it includes elimination of a literal fourth/third clone before
   canceling \(a-(1+2u)\). No nonzero output weight at either head
   row is needed and no middle-clock pivot is divided.
4. The exact characteristic-zero cofactor receipts exclude the
   double-pure head paired with rear Z or a genuine terminal ghost
   G. The endpoint therefore forces third-from-last physical
   weight \(b(5)\ne0\) and actual rear A. This does not exclude
   double-pure rear A; it also does not rule out fully hidden cubic
   defects with four or fewer distinct live abscissae.

## Lean endpoints and dependency order

Use the published all-live package at 1542247c or later, the visible
ghost native modules, the singular ghost Z/G native modules, and the
existing reviewed project modules. With those imports built, add in
this order:

1. SDIRKSevenHiddenThirdEntrance, SDIRKSevenHiddenClockGeometry,
   SDIRKSevenCubicPureMoments, SDIRKSevenDoubleCubicPure,
   SDIRKSevenHiddenCloneScalar, SDIRKSevenHiddenCloneRank,
   SDIRKSevenHiddenActualClone.
2. SDIRKSevenHiddenSimpleProgram, SDIRKSevenHiddenSimpleData,
   SDIRKSevenHiddenSimpleLeaf, SDIRKSevenHiddenSimpleSound,
   SDIRKSevenHiddenSimpleActual, SDIRKSevenHiddenSimpleActualCompiled.
3. SDIRKSevenHiddenFiveClockJoin (also uses
   RKCert.Research.SDIRKSevenEightStageGhostExclusion already on main),
   and SDIRKSevenHiddenCenterContact (independent extra paid A/A hook).

Compile with the pinned Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use one direct command
per module, `lean -j1 -M2200 -o "$OUT/$module.olean" "$module.lean"`,
with the output directory and the published dependency caches in
LEAN_PATH. The existing GhostExclusion import may require the regular
polynomial Splits dependency in a partial Mathlib installation.

* Actual clock-stability entry: `actual_clock_stable_double_pure`.
  `actual_two_ghost_hidden_double_pure` obtains it from exactly
  two ghosts; `actual_five_clock_hidden_double_pure` obtains it
  from full hiding and at least five distinct **live** clocks, reusing
  the published structural lemma (not its rational conclusion).
* `actual_double_cubic_pure_rear_A_of_replays` and
  `actual_clock_stable_rear_A_of_replays` are standard-axiom Native
  statements with two explicitly typed, exact finite arithmetic receipts.
* `actual_double_cubic_pure_rear_A` supplies only those two
  compiler-backed leaves; its printed axiom list is in axiom-receipt.txt.
* `ScalarCrossContacts.hiddenCenter` is the true paid, pivot-free
  extra fourth-clock identity for next A/A arithmetic. It does not
  assume \(T\ne0\), no matter how narrow the stage mask.

The standalone Lean arithmetic sources compile on stock Lean with
their portable dependency modules. See `stock-receipt.txt`. For
independent exact replay and the generated Lean constants, see the
adjacent strict-sdirk7-hidden-simple-exact-units packet.

