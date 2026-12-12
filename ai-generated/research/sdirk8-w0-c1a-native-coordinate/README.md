# Native verification of the signed W=0 coordinate c₁.a

The Lean theorem `actual_quadratic_W0_strict_c1_a_checked` checks the
strict first-column coordinate with exact factor `2*D`, not
`2*D^6`. The right-J expression uses only the paid first power and
the actual affine pair coefficients. It reuses the immutable signed
third-column left weights. The actual reflected integer list has at
most 29 slots, so the four direct packed equalities require no time
carry. This proof checks one coordinate, not a determinant or a stage
exclusion. It passed stock Lean 4.36.0 with `propext`,
`Classical.choice`, and `Quot.sound` only.

From the repository root, the candidate data can separately be
reproduced by the pinned single-coordinate driver:

    p=ai-generated/research/sdirk8-w0-c1a-native-coordinate
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
        "$p/exact-w0-c1a-activate.py" --repo "$PWD" --selector c1a --out "$out/out"
    cmp "$p/receipt.json" "$out/out/receipt.json"
    cmp "$p/ORDER.sha256" "$out/out/ORDER.sha256"
