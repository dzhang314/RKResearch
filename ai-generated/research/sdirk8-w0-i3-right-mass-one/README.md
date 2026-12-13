# SDIRK8 right mass pilot

This checks one radical component of the original right mass coordinate, using two exact calculation routes. The second route reads 17 actual coefficients in the original column cross; it does not assume that the varying opening is clean. This packet does not check the other components, the defect, or the full incidence.

From the repository root:

```sh
root="$PWD"
p=ai-generated/research/sdirk8-w0-i3-right-mass-one
(cd "$p" && sha256sum -c SHA256SUMS)
out="$(mktemp -d)/candidate"
(ulimit -v 262144; ulimit -t 10
 timeout --kill-after=1s 10s python3 -I -B "$p/exact-w0-i3-right-mass-one.py" \
   --repo "$root" --out "$out" --selector w0-i3-right-mass-one)
cmp "$out/receipt.json" "$p/receipt.json"
cmp "$out/ORDER.sha256" "$p/ORDER.sha256"
sha256sum -c "$p/ORDER.sha256"
```
