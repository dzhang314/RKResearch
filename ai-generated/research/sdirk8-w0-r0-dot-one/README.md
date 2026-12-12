# SDIRK8 bare determinant dot: radical limb one

The symbolic assembly identifies the determinant with the dot
of the three checked cross coordinates and the third signed column.
This packet checks only radical limb one of that bare dot. The
33-slot remainder reads exactly after removing the 32-slot high
carry under `t^33 = 0`. There is no outer scalar or target comparison.

Direct signed convolution and independently grouped packed evaluation
at radix 2^1680 agree. They use 13,080 scalar products, 869 packed
products and no divisions. Stock Lean 4.36.0 dual builds yielded
identical artifacts. The single kernel decision has only `propext`;
the general quotient read additionally uses `Quot.sound`.

From repository root:

    p=ai-generated/research/sdirk8-w0-r0-dot-one
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/ORDER.sha256"
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
      "$p/exact-w0-r0-dot-one.py" --repo "$PWD" --selector dot-one --out "$out/out"
    cmp "$p/receipt.json" "$out/out/receipt.json"
    cmp "$p/ORDER.sha256" "$out/out/ORDER.sha256"
