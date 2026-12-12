# Checked bare SDIRK8 first-residual determinant

The three tail limbs complete the bare determinant tape, using
the previously checked limb one without rerunning it. The exact
signed dot products give 65-slot results, each split into 33
retained and 32 high slots. The final theorem identifies the
bare determinant in any commutative ring under the radical
quartic relation and `t^33 = 0`. It does not compare that tape
with the target or use the outer target multiplier.

Each tail selector ran separately, by direct signed convolution
and independently grouped packing at radix 2^1480. The exact
scalar/packed counts were 16452/875, 23298/884 and 19824/878,
with no division. Stock Lean 4.36.0 builds were byte-identical
in pairs. The three closed kernel decisions use only
`propext`; the final theorem has only `propext`,
`Classical.choice` and `Quot.sound`.

From the repository root, reproduce one of zero, two, or three:

    p=ai-generated/research/sdirk8-w0-r0-dot-tail
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    part=zero
    sha256sum -c "$p/$part/ORDER.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
      "$p/exact-w0-r0-dot-tail.py" --repo "$PWD" --selector "dot-$part" --out "$out/out"
    cmp "$p/$part/receipt.json" "$out/out/receipt.json"
    cmp "$p/$part/ORDER.sha256" "$out/out/ORDER.sha256"
