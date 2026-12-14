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

## Reuse the checker for a three-operation block

The [scaled residue chain](../../lean/RKCert/ReviewedNative/PackedScaledResidueChain.lean)
keeps the fixed program separate from its generated witnesses. It
reads signed combinations and products at the selector root without
canceling any integer scale. Forward references fail.

The first real block forms two differences between fixed centered
squares and the proved variable square, and multiplies them.
The [pair audit](src/AuditSDIRK8PrimitiveAPairChain.lean) proves the
exact product, with packing width 1,280 and coefficient budget 1,238 bits.
It rejects a first-row self-reference. A [separate audit](src/AuditSDIRK8PrimitiveAPairChainNegative.lean)
rejects an altered remainder despite identical packed evaluation.
Generate the data module without tracking its coefficients:

```bash
python "$PACKET/export-a-pair-chain.py" "$DATA" > \
    "$WORK/src/RKCert/ReviewedNative/SDIRK8PrimitiveAPairChainData.lean"
```

Use the same replay setup, with the square check already built.
Copy the shared chain source and replay it, the generated data,
`AuditSDIRK8PrimitiveAPairChain`, then its negative audit.
Both pinned versions, Lean 4.34.1 and 4.36.0, checked all four
modules in the kernel. The typed pair and negative claims use only
the standard three axioms. This is one three-operation block,
not the full grouped inverse.
