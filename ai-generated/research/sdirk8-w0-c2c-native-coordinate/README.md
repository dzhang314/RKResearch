# Native verification of the signed W=0 coordinate c₂.c

The Lean theorem `actual_quadratic_W0_clock_c2_c_checked` checks the
clock-polar coordinate with its exact factor `2*D^6`. Along with
the separately checked c₂.a and c₂.b coordinates it completes the
three coordinate reads of column 2. No determinant, residual, or
stage exclusion is proved by this bundle. The wrapper was built on
stock Lean 4.36.0 with only `propext`, `Classical.choice`, and
`Quot.sound` in its axiom audit.

The generator uses the immutable c₂.b arithmetic helpers and does
not rerun that coordinate. It independently checks the 16 clock
moment entries, including the orientation of their row factor,
and compares all 72 projected weight slots. Only c₂.c is enabled.
From the repository root:

    p=ai-generated/research/sdirk8-w0-c2c-native-coordinate
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
        "$p/exact-w0-right-coordinate.py" --repo "$PWD" --selector c2c --out "$out/out"
    cmp "$p/receipt.json" "$out/out/receipt.json"
    cmp "$p/ORDER.sha256" "$out/out/ORDER.sha256"
