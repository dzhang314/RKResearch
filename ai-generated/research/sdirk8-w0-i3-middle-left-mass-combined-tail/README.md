# The remaining three left mass prefixes

This packet reproduces only radical limbs 0, 2, and 3 of the actual W=0 middle-slot mass coordinate. It uses the already verified six weights, eight dot prefixes, and previous limb 1; it does not regenerate those operands. It does not check any right coordinate or the full incidence.

From the repository root, choose one of `combined-zero`, `combined-two`, and `combined-three`. Use a fresh absolute output path outside the repository, in an existing canonical directory.

```sh
root="$PWD"
packet=ai-generated/research/sdirk8-w0-i3-middle-left-mass-combined-tail
(cd "$packet" && sha256sum -c SHA256SUMS)
selector=combined-zero
out="$(mktemp -d)/candidate"
(ulimit -v 262144; ulimit -t 10
 timeout --kill-after=1s 10s python3 -I -B \
   "$packet/exact-w0-i3-middle-left-mass-combined-tail.py" \
   --repo "$root" --out "$out" --selector "$selector")
cmp "$out/receipt.json" "$packet/$selector.receipt.json"
cmp "$out/ORDER.sha256" "$packet/$selector.ORDER.sha256"
sha256sum -c "$packet/$selector.ORDER.sha256"
```

The selector compares two exact folding procedures on 16 slots. The Lean CombinedChecked module joins the three independently checked results with the already verified fourth limb.
