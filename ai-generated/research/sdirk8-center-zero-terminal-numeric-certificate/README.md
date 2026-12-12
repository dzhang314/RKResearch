# Exact arithmetic for the SDIRK8 center-zero terminal factors

The [literal terminal factorization](../../lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter0TerminalFactorization.lean) was independently checked in stock Lean 4.36.0. It applies to the exact determinant in the physical zero-transport theorem.

Run `bash replay.sh` to regenerate and check the finite arithmetic. Both the short clock product and the common bare word have remainder coprime to the oriented cubic modulo 1031. The check uses 12, 38, and 28 raw coefficients for the clock product, derivative scale, and common word, and 7 for the final inverse product. The formula and an independently evaluated scalar version agree on enough points for each degree bound. The replay checks all 30 source hashes and the exact expected output, receipt, and generated Lean data file hash.

This packet is an exact Python replay, not yet a Lean proof that the literal determinant factors have those values. It does not close the center-zero chart in Lean, and it makes no assertion about the distinct center-one chart.
