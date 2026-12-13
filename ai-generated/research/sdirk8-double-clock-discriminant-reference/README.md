# Exact order-eight SDIRK double-clock reference values

This packet records two exact coefficient-five reads of the literal clock tensor
on the quadratic double-clock chart. It does not establish the two sample fits
in Lean and therefore does not yet prove the discriminant of the actual clock
nonzero in Lean.

The driver reads the pinned original tensor atoms through degree five only.
It compares nested Horner evaluation with direct weighted powers and
independently checks the positive integer norm by multiplication of all four
signed conjugates. The receipt records 353,119 scalar multiplications and
15,350 radical multiplications, with no packed products or exact divisions.
The two Lean files named in ORDER are in
`ai-generated/lean/RKCert/ReviewedNative/`. Their stock Lean 4.36.0 builds
are byte-identical on repeat; the norm theorem uses default `decide`,
and its axiom audit reports only `propext`.

For a copy of the pinned checkout, run from the repository root with an
absent temporary destination:

    d=$(mktemp -d)
    env -i PATH=/usr/bin:/bin LC_ALL=C TZ=UTC timeout 20s \
      python3 -I -B ai-generated/research/sdirk8-double-clock-discriminant-reference/exact.py \
      --repo . --out "$d/out"
    cmp "$d/out/receipt.json" ai-generated/research/sdirk8-double-clock-discriminant-reference/receipt.json

The remaining step is a kernel-checked binding of both reference values to the
original coefficient expressions. This packet does not handle lifted branches
or incidence.
