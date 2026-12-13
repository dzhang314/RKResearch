# SDIRK8 W=0 suffix mass product: selected radical coefficient

This exact replay checks only the coefficient of (z^1) in the reduced product of the two existing scaled mass tapes, through the first sixteen powers of the time variable. Direct signed convolution and balanced digit extraction from four packed products agree on all sixteen integers. The operand tapes are reused, not copied. The other radical coefficients, other bands, and final signed incidence are not checked here.

The exact replay completed under a ten-second, 256 MiB cap. A separate monolithic stock Lean check of this coefficient hit the resource cap, so this packet is **exact arithmetic only**, not a Lean certificate for the product.

From the repository root, choose an absent output directory under /tmp:

```sh
root=$(pwd -P)
packet="$root/ai-generated/research/sdirk8-w0-i3-suffix-u0-one"
(cd "$packet" && sha256sum -c SHA256SUMS)
sha256sum -c "$packet/ORDER.sha256"
out=/tmp/sdirk8-w0-i3-suffix-u0-one-replay
(ulimit -v 262144; ulimit -t 10
 exec timeout --kill-after=1s 10s python3 -I -B "$packet/exact-w0-i3-suffix-u0-one.py" \
   --repo "$root" --out "$out" --selector w0-i3-suffix-u0-one)
cmp "$packet/receipt.json" "$out/receipt.json"
```
