# Homogeneous raw deck and ordinary nodal coefficient reads (native)

Over every commutative coefficient ring, if the four supplied
cofactors have cap d, the actual six homogeneous clock pairs
have cap labels 0, 0, d, d+6, d+6, d, with explicit coefficient
pairs at those caps. The central pairs read precisely the
unshifted and singly shifted archive cells, with no division.
The tagged marked-word source and top maps are proved equal to
the literal earlier filtered archivePairWord.

For each of the first three ordinary rows, the selected pair's
cap plus the interior word cap is exactly 3d+12. Restoring the
last pair adds d; the signed head adds three. Both original
E/O reads are therefore at cap 4d+15, with explicit coefficient
values via leadingSignedFlow. In particular, the actual raw
cofactors give d=18 and all six ordinary E/O reads at cap 87.

The packet treats neither a deflated cofactor nor the fifth-row
numerator, the ordinary incidence determinant, a valuation, or
a stage-exclusion claim. No nonzero/field premise is imposed.
AXIOMS.out records the exact nine-name standard-only audit.

The fresh three modules reuse the checked fixed-cap flow,
balanced and raw-cofactor packets from public parent
390e31bcdf0d4274b83d8ab6cf64e2c8f600a124. Their input manifests
are pinned, not copied. Give replay the independently verified
ancestor closure and these object families:

```sh
python -B replay.py --repo "$REPO" --library-root "$REPO/.lake/packages" \
  --lean "$LEAN" --ancestor "$VERIFIED_OBJECTS" \
  --output "$FRESH_EMPTY_OUTPUT"
```

Multiple --ancestor overlays are supported; --verify-only
checks exact source/lock and ancestor bytes without compiling.
Fresh builds use serial stock Lean 4.36.0, 30 seconds / 3 GiB per
source, and reject unexpected diagnostics or axiom output.
