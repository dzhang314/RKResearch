# Checked second SDIRK8 determinant cross coordinate

The three remaining limbs complete the checked radical limb one
of `c1.c*c2.a - c1.a*c2.c`. Each exact signed comparison splits
a 61-slot result into a 33-slot remainder and 28-slot high carry.
The final theorem assembles all four limbs under the radical quartic
and time relation `t^33 = 0`. It does not check the third cross
coordinate, the dot product, or the target equality.

Each selector ran independently. Scalar/packed operation counts
were 9710/565, 13594/571, and 11652/567, without division.
Both signed convolution and independently grouped packing were
checked at radix 2^1024. Stock Lean 4.36.0 compiled each module
twice with identical artifacts. The three kernel `decide`
theorems use only `propext`; the final join uses `propext`,
`Classical.choice`, and `Quot.sound`. Limb one was not rerun.

From the repository root, to reproduce one of zero, two, or three:

    p=ai-generated/research/sdirk8-w0-r0-cross-b-tail
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    part=zero
    sha256sum -c "$p/$part/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
      "$p/exact-w0-r0-cross-b-tail.py" --repo "$PWD" --selector "cross-b-$part" --out "$out/out"
    cmp "$p/$part/receipt.json" "$out/out/receipt.json"
    cmp "$p/$part/ORDER.sha256" "$out/out/ORDER.sha256"
