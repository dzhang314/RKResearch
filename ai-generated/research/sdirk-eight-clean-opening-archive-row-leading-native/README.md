# Actual rear-bracket and ordinary raw row coefficient reads (native)

Over every commutative coefficient ring, the opposite-variable
scalar caps are two for beta, three for the feed, and three for
each of the three signed coefficients. The prescribed reads are
respectively -1, -1, and (2,-4,1). Consequently, with homogeneous
q,y at cap d, the three literal rear brackets have caps 5+d,
3+2d,5+3d and top values

    D = -10q + 2y
    T = 2q^2 - 4qy + y^2
    P = 12q^3 - 36q^2y + 18qy^2 - 2y^3.

Their actual BE and ZE reads, given E/O cap b, are at caps
b+5+d and b+5+3d. The forward cubic has cap 3d with constant
forward coefficients. Thus the three ordinary row columns
share cap b+5+4d. For the actual raw clock deck the preceding
native packet gives E/O cap87, and the selected pair caps
0,0,18. The actual archiveCleanPolynomialRow therefore has
row caps 92,92,164 for its three ordinary rows.

No fifth numerator, determinant, cofactor guard division,
valuation, or stage-exclusion conclusion is asserted.
AXIOMS.out records the exact ten-name standard-only audit.

The fresh three modules reuse the five previously published
fixed-cap flow, cell, cofactor, and nodal packets from parent
7892cd1665b24728745f9cf94c738708838fff56. Their pinned manifests
and checked object families are inputs, not duplicate sources:

```sh
python -B replay.py --repo "$REPO" --library-root "$REPO/.lake/packages" \
  --lean "$LEAN" --ancestor "$VERIFIED_OBJECTS" \
  --output "$FRESH_EMPTY_OUTPUT"
```

Multiple --ancestor overlays are supported; --verify-only
checks exact inputs without launching Lean. The fresh stock
Lean 4.36.0 build is serial, capped 30 seconds / 3 GiB each,
and rejects unexpected diagnostics or axiom output.
