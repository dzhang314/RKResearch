# Checked third SDIRK8 determinant cross coordinate

The four checked radical limbs give
`c1.a*c2.b - c1.b*c2.a`. The exact signed comparisons each
split 61 coefficients into a 33-slot remainder and 28-slot
high carry. The final theorem uses the radical quartic and
`t^33 = 0`. With the previously checked A and B, all cross
coordinates are now verified. The determinant dot product and
the target equality are not checked here.

Each selector ran independently, with direct signed convolution
and a grouped packed check at radix 2^1024, without division.
Stock Lean 4.36.0 dual builds were byte-identical. Each of the
four kernel decisions depends only on `propext`; the final join
also uses `Classical.choice` and `Quot.sound`.

From the repository root, reproduce one of zero, one, two, or three:

    p=ai-generated/research/sdirk8-w0-r0-cross-c
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    part=one
    sha256sum -c "$p/$part/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
      "$p/exact-w0-r0-cross-c.py" --repo "$PWD" --selector "cross-c-$part" --out "$out/out"
    cmp "$p/$part/receipt.json" "$out/out/receipt.json"
    cmp "$p/$part/ORDER.sha256" "$out/out/ORDER.sha256"
