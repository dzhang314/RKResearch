# Native verification of the signed W=0 coordinate c₂.b

The Lean theorem `actual_quadratic_W0_mass_c2_b_checked` checks the
single signed mass-polar coordinate, multiplied by the exact factor
`2*D^6`. It is not a verification of the whole column or a residual
or determinant. The right W circuit reuses the paid time-power tapes
and the existing signed right-read proof, with a new short polar
weight bank. Four stock kernel `decide` checks verify the carries.
The wrapper was built with stock Lean 4.36.0; its only reported axioms
are `propext`, `Classical.choice`, and `Quot.sound`.

The candidate data generator checks all 21 input hashes, compares
two calculations of its short integer stencils, and certifies the
packed outputs against independent arithmetic. This is a reproduction
step, separate from the native theorem. From the repository root:

    p=ai-generated/research/sdirk8-w0-c2b-native-coordinate
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
        "$p/exact-w0-c2b.py" --repo "$PWD" --out "$out/out"
    cmp "$p/receipt.json" "$out/out/receipt.json"
    cmp "$p/ORDER.sha256" "$out/out/ORDER.sha256"
