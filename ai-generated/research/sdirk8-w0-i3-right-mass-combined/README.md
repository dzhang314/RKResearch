# Remaining right-mass prefixes

One exact selector checks the three unpaid radical components 0, 2 and 3, each through time degree 15. It reuses the verified dot operands and compares the signed reduction of six raw columns to an independent parity-based product. The previously checked component 1, the other right coordinate, and the full incidence are not recomputed here.

From the repository root:

```sh
root="$PWD"
p=ai-generated/research/sdirk8-w0-i3-right-mass-combined
(cd "$p" && sha256sum -c SHA256SUMS)
out="$(mktemp -d)/candidate"
(ulimit -v 262144; ulimit -t 10
 timeout --kill-after=1s 10s python3 -I -B "$p/exact-w0-i3-right-mass-combined.py" \
   --repo "$root" --out "$out" --selector w0-right-mass-zero-two-three)
cmp "$out/receipt.json" "$p/receipt.json"
cmp "$out/ORDER.sha256" "$p/ORDER.sha256"
sha256sum -c "$p/ORDER.sha256"
```
