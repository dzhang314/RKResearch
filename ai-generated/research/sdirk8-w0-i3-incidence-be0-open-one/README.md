# One SDIRK8 opening coefficient

This packet checks the first time slot affected by the opening shift in the coefficient of minus E in row zero of the graded BE formula. It compares the coefficient of time degree one and radical degree one by evaluating the graded quintic weights directly and by independently expanding the original rear-bracket polynomial and applying the opening weights to its stencil. Both routes read the same previously checked first and second time slots of the relevant power tapes. One integer is emitted; no suffix product or final incidence is evaluated.

From the repository root:

```sh
root=$(pwd -P)
packet="$root/ai-generated/research/sdirk8-w0-i3-incidence-be0-open-one"
(cd "$packet" && sha256sum -c SHA256SUMS)
sha256sum -c "$packet/ORDER.sha256"
out=/tmp/sdirk8-w0-i3-incidence-be0-open-one-replay
(ulimit -v 262144; ulimit -t 10
 exec timeout --kill-after=1s 10s python3 -I -B "$packet/exact-w0-i3-incidence-be0-open-one.py" \
   --repo "$root" --out "$out" --selector w0-i3-incidence-be0-open-z1-order1)
cmp "$packet/receipt.json" "$out/receipt.json"
```
The two symbolic weight-to-opening identities passed stock Lean 4.36.0. The numerical comparison above passed exact arithmetic; its separate monolithic Lean coefficient check did not fit the resource cap and is not certified here.
