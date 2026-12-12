# One signed SDIRK8 determinant cross-product limb

This packet verifies only radical limb zero of the first cross
coordinate, `c1.b*c2.c - c1.c*c2.b`. The exact width-60 result
splits into a 33-slot remainder and a 27-slot high carry. The
Lean theorem drops the carry only when the time variable has
33rd power zero. It does not certify any other limb, a dot product,
or equality to the residual target.

Two independent integer calculations use the signed convolution
and a grouped radix check at base 2^1024. The bounded replay recorded
9,540 scalar products, 560 packed products, no divisions, and
maximum scalar/packed sizes of 961 and 61,374 bits. Both the data
and checker modules were reproduced byte-identically in two stock
Lean 4.36.0 builds. The Boolean comparison uses kernel `decide`
and depends only on `propext`. The quotient read also uses
`Quot.sound`.

From the repository root, verify and reproduce the sealed files:

    p=ai-generated/research/sdirk8-w0-r0-cross-a-zero
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/ORDER.sha256"
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    out="$(mktemp -d)"
    timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
      "$p/exact-w0-r0-cross-a-zero.py" --repo "$PWD" --selector cross-a-zero --out "$out/out"
    cmp "$p/receipt.json" "$out/out/receipt.json"
    cmp "$p/ORDER.sha256" "$out/out/ORDER.sha256"

The two public axiom queries are in `Audit.lean`. After building its
import, run it with `lake env lean` from `ai-generated/lean`.
