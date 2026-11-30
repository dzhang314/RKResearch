# Dimension of a literal ghost restriction

For any finite coordinate type, the kernel of multiplication by the actual weights has dimension exactly the number of literal zero weights. A ghost-supported row space costs its full dimension in the annihilator restricted to these coordinates. The proof checks that the raw coordinate kernel plus its ordinary dot-product annihilator is the full room; it does not assume a generic subspace is nondegenerate over all fields.

Direct public prerequisite: RKCert.ReviewedNative.RowAnnihilator. Replay on Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with a fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERKNativeGhostRelativeRank.olean" ERKNativeGhostRelativeRank.lean

Direct replay: 11.088 s wall, 2.476 s user. Both endpoints print only propext, Classical.choice, and Quot.sound. Unused Fintype and deprecated synonym lint only. This is a pinned module-style Mathlib check, not an Init replay or in itself an ERK branch exclusion.
