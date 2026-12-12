# Exact comparison of the W = 0 first residual

The four already checked bare determinant lists match the original signed first residual, with 12 structural zeros and 120 tail entries. For each tail entry the exact replay checks both the outside-scale integer product and a cross multiplication against the literal rational denominator. It uses 554 scalar products (at most 1287 bits), no packing, no exact divisions, and no determinant recomputation. The scale remains outside the polynomial representation.

The three module-style Lean files in `LEAN_INPUTS.sha256` build on stock Lean 4.36.0 and pass the axiom audit. They provide the slot-to-list implication, specialize the determinant read to the original quotient, and check one scalar slot unconditionally. The remaining scalar slots and the unconditional original residual statement are not yet checked in Lean. No other residual, incidence conclusion, or SDIRK8 stage bound is established by this packet.

Replay from an isolated scratch directory with the repository's absolute path and a new output path:

    timeout 5s python3 -I -B /path/to/exact-w0-r0-linear-fit.py --repo /absolute/repo --selector w0-r0-linear-fit --out /absolute/new/output
