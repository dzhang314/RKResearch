# Native verification of the signed W=0 coordinates c₃.b and c₃.c

The two Lean theorems `actual_quadratic_W0_mass_c3_b_checked` and
`actual_quadratic_W0_clock_c3_c_checked` verify the remaining positive
column-three reads with exact factor `2*D^6`. They share a symbolic
projection and actual adapter, with separate pinned numerical
weights and carry decisions. Both wrappers passed stock Lean 4.36.0;
the only reported axioms are `propext`, `Classical.choice`, and
`Quot.sound`. The bundle does not verify the determinant or the
stage exclusion.

The generator uses the earlier checksum-pinned helpers without
rerunning their coordinates. It checks the 16 mass or clock matrix
entries, the signed left-W orientation and all 72 short weights
independently. Each invocation requires exactly one coordinate.
From the repository root, select either `c3b` or `c3c`:

    p=ai-generated/research/sdirk8-w0-c3-polar-native-coordinates
    sel=c3b
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/$sel.ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
        "$p/exact-w0-c3-polar-activate.py" --repo "$PWD" --selector "$sel" --out "$out/out"
    cmp "$p/$sel.receipt.json" "$out/out/receipt.json"
    cmp "$p/$sel.ORDER.sha256" "$out/out/ORDER.sha256"
