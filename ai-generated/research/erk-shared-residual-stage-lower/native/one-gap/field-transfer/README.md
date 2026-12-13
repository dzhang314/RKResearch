# Shared field transfer and a 71-module one-gap build

The one-gap certificate passed on **Lean 4.34.1** and **Lean 4.36.0** after sharing the residue-field proof used by strict, lower-triangular, unit-diagonal, and common-diagonal bounds. The callback receives the coefficient map. It can transport equalities (including stiff accuracy) and unit diagonals; arbitrary nonzero entries are not assumed to survive. Legacy theorem statements and import visibility are unchanged.

For the smaller build, use the [original 72-module ledger](../RING-BUILD.tsv) in the same order, omit **RKCert.ReviewedNative.ERKUniform**, and replace the four hashes listed in [OVERRIDES.tsv](OVERRIDES.tsv). The first three files are ordinary repository sources. To obtain the fourth source, change only the standalone wrapper's import in the isolated replay source tree, not in the archived packet:

    sed 's/^import RKCert.ReviewedNative.ERKUniform$/import RKCert.ReviewedNative.ChangeCoefficients/' RKPaidLayerStageBound.lean > RKPaidLayerStageBound.lean.next
    mv RKPaidLayerStageBound.lean.next RKPaidLayerStageBound.lean

Verify the generated hash against OVERRIDES.tsv before compiling. This one-line projection avoids storing a second endpoint source and does not remove ERKUniform for other callers.

The [dual-version receipt](receipt.json) covers the 71-module closure, direct legacy clients, and the ERKUniform-only import. Each replay recompiled the three affected endpoint modules and reused 68 authenticated artifacts from the same version. Earlier packets remain unchanged at their published revisions. Neither Lean 4.35 nor 4.37 RC has been checked for this certificate.
