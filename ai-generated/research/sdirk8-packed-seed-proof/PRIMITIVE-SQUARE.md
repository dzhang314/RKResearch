# Factoring out integer content before a packed product

A coefficient list can carry an integer scale separately. If a packed
certificate checks the product of two unscaled lists modulo the selector,
the [shared readout](../../lean/RKCert/ReviewedNative/PackedResidueScaleReadout.lean)
restores their scales at a root. It multiplies back by the scales rather
than canceling them, so it works over any commutative ring.

The [centered-a square audit](src/AuditSDIRK8PrimitiveASquare.lean) uses
this readout on a factor from the SDIRK8 candidate. It derives the
degree-bounded residue with the existing packed candidate generator and
checks both the equality and the strict coefficient bound. The
chosen packing width is 1,152 bits, compared with 1,536 in the original
a-square check. The new coefficient bound has 1,077 bits.

Follow the [original replay setup](README.md) for the pinned data and
the same-pin dependencies of `SDIRK8CenterAProduct`. The old three
a-centered audits are not imports. Generate the two scale integers
into the isolated overlay, not the repository:

```bash
python "$PACKET/export-a-square-scales.py" "$DATA" > \
    "$WORK/src/RKCert/ReviewedNative/SDIRK8PrimitiveASquareScales.lean"
```

This requires python-flint. The generated file has SHA-256
`a5b70269c7ba6e446adb6db37540aea1ea657a2e62155209329c6e87f90205f5`.
With the active source for the shared readout copied into the same
overlay, use the original replay function on these three modules:

```bash
replay_modules RKCert/ReviewedNative/PackedResidueScaleReadout \
    RKCert/ReviewedNative/SDIRK8PrimitiveASquareScales \
    AuditSDIRK8PrimitiveASquare
```

On both Lean 4.34.1 and 4.36.0 all three compiled with warnings as errors
and passed independent kernel replay. The exact typed square readout
has only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. This checks one squared factor, not the grouped inverse
or the order of the tableau. Original sources and checksums are unchanged.
