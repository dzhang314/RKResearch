# Native verification of the signed W=0 coordinate c₃.a

The Lean theorem `actual_quadratic_W0_strict_c3_a_checked` checks the
strict coordinate of the positive third column with its exact factor
`2*D^6`. Both short left weight components are negated to use the same
negative-outer W circuit as column two. This bundle does not verify
the other coordinates, the determinant, or the stage exclusion.
The wrapper was built with stock Lean 4.36.0, with only `propext`,
`Classical.choice`, and `Quot.sound` in its axiom audit.

The generator does not rerun either earlier coordinate. It checks
their immutable helper hashes and receipts, independently verifies all
six left W pair coefficients and shifts and compares all 84 short
weights. Only c₃.a is enabled in this driver. From the repository root:

    p=ai-generated/research/sdirk8-w0-c3a-native-coordinate
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
        "$p/exact-w0-c3a.py" --repo "$PWD" --selector c3a --out "$out/out"
    cmp "$p/receipt.json" "$out/out/receipt.json"
    cmp "$p/ORDER.sha256" "$out/out/ORDER.sha256"
