# Native exact 4 by 4 affine-cardinal coefficient determinant

The literal matrix columns are quartic-quotient coefficient vectors of H_t, X H_t, the exact divided difference (H_s-H_t)/(s-t), and its X multiple. The first Lean module proves native Matrix.det equals its explicit integer expansion using a Laplace expansion and field-independent ring normalization. The second binds the exact reduced remainder and the integer inverse identity, so this determinant is nonzero for every ordered pair of distinct actual scaled roots. The typed quotient argument uses the exact factor equation of the synthetic quotient and no finite specialization of putative field values. This packet does not yet bind the four actual primitive reads or a tableaux contradiction.

The independent exact fixture and Python replay are in the already published sibling `erk12-fixed-affine-cardinal-ordered-unit`. The generator in this packet verifies the source-to-data link:

    python3 make_lean.py raw | diff - ERK12AffineCardinalRaw.lean
    python3 make_lean.py unit | diff - ERK12AffineCardinalUnit.lean

Public imports: Raw imports ERK12NativeCardinalPairBezout plus the pinned Mathlib matrix determinant and finite-vector modules; Unit publicly imports Raw. Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12AffineCardinalRaw.olean" ERK12AffineCardinalRaw.lean
    lean -j1 -M2200 -o "$FRESH/ERK12AffineCardinalUnit.olean" ERK12AffineCardinalUnit.lean

Direct times 7.686 s and 5.474 s. Both printed endpoints use only propext, Classical.choice, Quot.sound. No native compiler receipt.
