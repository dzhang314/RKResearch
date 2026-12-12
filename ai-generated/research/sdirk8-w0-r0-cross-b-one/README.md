# SDIRK8 signed second cross coordinate: radical limb one

The shared B/C module proves the cyclic signs and shows how to
assemble each cross coordinate once its four limbs are checked.
This packet checks only radical limb one for B,
`c1.c*c2.a - c1.a*c2.c`. The carry is removed exactly using
`t^33 = 0`; three more B limbs, all of C, the determinant dot
product, and the target equality remain.

The isolated calculation agrees by signed convolution and a
grouped packed check at base 2^1024. It took 7,768 scalar
products, 561 packed products and no divisions. Stock Lean
4.36.0 dual builds gave identical artifacts. The kernel
`decide` uses only `propext`; the carry read also uses
`Quot.sound`. No A calculation is repeated.

From repository root:

    p=ai-generated/research/sdirk8-w0-r0-cross-b-one
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/ORDER.sha256"
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
      "$p/exact-w0-r0-cross-b-one.py" --repo "$PWD" --selector cross-b-one --out "$out/out"
    cmp "$p/receipt.json" "$out/out/receipt.json"
    cmp "$p/ORDER.sha256" "$out/out/ORDER.sha256"
