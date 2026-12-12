# Checked first SDIRK8 determinant cross coordinate

The three tail limbs complete the previously checked constant limb
of `c1.b*c2.c - c1.c*c2.b`. Each exact signed comparison has a
33-slot remainder and 27-slot high carry, with radix 2^1024.
The final theorem assembles all four checked limbs assuming
the radical quartic relation and the exact time relation
`t^33 = 0`. It establishes only this cross coordinate, not the
other two coordinates, the determinant dot product, or target fit.

Each tail selector ran once in isolation with direct signed
convolution and an independent grouped packed verification.
The scalar/packed operation counts were 7632/556, 13356/566,
and 11448/562, and no division was used. The separate checker
modules each have only `propext`; the joined theorem also uses
`Quot.sound`. Each module was built twice, byte-identically, in
stock Lean 4.36.0. The existing limb zero was not recomputed.

From repository root, verify pinned inputs and reproduce any selected
tail independently (set `part` to one, two, or three):

    p=ai-generated/research/sdirk8-w0-r0-cross-a-tail
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    part=one
    sha256sum -c "$p/$part/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
      "$p/exact-w0-r0-cross-a-tail.py" --repo "$PWD" --selector "cross-a-$part" --out "$out/out"
    cmp "$p/$part/receipt.json" "$out/out/receipt.json"
    cmp "$p/$part/ORDER.sha256" "$out/out/ORDER.sha256"
