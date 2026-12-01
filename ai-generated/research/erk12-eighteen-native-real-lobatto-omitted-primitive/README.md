# Exact real Lobatto omitted-clock primitive laws

Both laws are unconditional real scalar theorems. The reflected law takes
up to three distinct actual values among the five roots of D and the clock
one and a different target in that same six-value grid. The forward law
takes exactly four distinct actual factors among the five roots of D and
zero, and a target among the five roots and one that is not a factor.
Both prove that the primitive of X times the monic nodal product does
not vanish at the target.

The grid is matched by actual D-root coverage, with each fine rational
interval attached to a canonical index. The arbitrary finite root selection
maps to an exact indexed stock mask, preserving cardinality and the monic
polynomial, and the same primitive instance is paid by interval semantics.
The integer strong-sign receipts are the already published 156 reflected
and 40 forward checks. No interval midpoint substitutes for an actual
root, no projection overlap is accepted, and no compiler axiom is used.

Pinned direct order, Lean 4.36.0 with Mathlib fc4f59e:
1. ERK12WidthEighteenLobattoIndexedGrid.lean (the real root boxes);
2. ERK12WidthEighteenLobattoMaskTransfer.lean (the above and the exact
   public GaussIntervalSubsets enumeration lemma);
3. ERK12WidthEighteenRealLobattoOmittedPrimitive.lean.

Exact worker times 2.07, 1.72, 1.28 seconds, single thread. The first
file has a harmless redundant tactic linter warning. All `#print axioms`
give only propext, Classical.choice, Quot.sound.
