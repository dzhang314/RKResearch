# SDIRK8 center-zero fourth-cofactor carry

This packet reproduces the certificate reducing the signed fourth cofactor modulo the oriented cubic over the residue field of characteristic 1031. It verifies only this cofactor, not the projected determinant or the full stage exclusion. The generated Lean theorem is `actual_center_zero_r3_mod_cubic`.

From the repository root, run:

```sh
e=ai-generated/lean/evidence/reviewed-native-sdirk8-center-zero-r3
r=ai-generated/lean/RKCert/ReviewedNative
tmp=$(mktemp -d)
(cd "$e"; sha256sum -c SHA256SUMS)
python3 -B "$e/generate.py" "$PWD" "$r/SDIRK8CleanOpeningArchiveVerticalCenter0FourthCofactorRead.lean" "$tmp/r3"
cmp "$e/receipt.json" "$tmp/r3/receipt.json"
cmp "$r/SDIRK8CleanOpeningArchiveVerticalCenter0R3ResidueCarry.lean" "$tmp/r3/SDIRK8CleanOpeningArchiveVerticalCenter0R3ResidueCarry.lean"
```

The generator uses six pinned source modules. It verifies the determinant's orientation at 23 integer points and the integer carry identity. The Lean proof checks the carry without relying on the Python execution.
