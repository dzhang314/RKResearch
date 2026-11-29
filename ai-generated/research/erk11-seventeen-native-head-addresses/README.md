# Stock literal low head and high leakage addresses

The two modules bind the raw exact circuit structure of the real 17-stage witness before evaluation to real coefficients.

- "HighLeakCode.lean" verifies all 21 strict low taps (including all six affine seventh-row taps), six L coefficients, five derivative coefficients, seven exact L and derivative reads, and seven actual G values with the two physical opposite signs. It matches the first genuine high residual to root output 0, register 236; on each later high row it matches the actual first-high tap to its guarded leakage-drive formula. The normalized quotient's denominator (103) and the first derivative denominator (2178) are both separated from zero by the existing material guards.
- "HeadNormalizationScaleCode.lean" verifies that each of the six unscaled quotient coefficients is multiplied by the actual normalizer (address 105) to recover the six stored G coefficients. The guard concerns the actual low-anchor quotient, not the separate signed amplitude (address 6).

Both were checked under stock Lean 4.36.0, with no axioms in the gate reports. Compile after "LowTailCode" and "LeakPolynomialCode"; the second file imports the first. These are register identity proofs, not assertions yet about the real rooted profiles or the nominal model at those addresses.
