# Quadratic W=0: H dot P, radical limb 1

The first selected dot-product limb uses the three checked (H)
coordinates and the plain signed (P) column. The fold is (r_1-r_5);
the full expression splits into 32 retained and 28 high time slots.
Independent exact comparison used 10,892 scalar products, 796
packed products, and no divisions.

The symbolic modules verify the variable-width carry, the physical
sign and scale of the dot, and the negative rear-guard term in the
peeled second residual identity. The separate arithmetic leaf
verifies only limb 1. Stock Lean 4.36.0 compiled each module twice
with byte-identical artifacts; both axiom audits are included.

Reproduce from the repository root with selector `h-dot-p-one`
and a fresh absent output path. No other limb or residual fit is proved.
