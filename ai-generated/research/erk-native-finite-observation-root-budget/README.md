# Finite observation and head root budget

For an injective finite list of numerical labels, if each local nonnegative integer rank debit is bounded by the sum of three indicators (in the observed set, root of a fixed nonzero polynomial of degree <= r, numeric zero), their total is at most observed.card + r + 1. Overlaps are deliberately charged again for an upper bound. The proof explicitly includes roots of multiplicity, using the distinct roots bounded by multiset roots, and counts the numeric origin separately. No geometry, tableau assumption, or physical global surjectivity enters.

Public imports: Mathlib.Algebra.Polynomial.Roots and Mathlib.Algebra.Order.BigOperators.Group.Finset. Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERKNativeRootBudgetSum.olean" ERKNativeRootBudgetSum.lean

Direct check: 13.476 s wall, 2.200 s user. The theorem lists only propext, Classical.choice, Quot.sound.
