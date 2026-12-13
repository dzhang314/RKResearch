# Exact replay of the remaining stripped SDIRK8 dot-product limbs

One driver checks limbs 0, 3, or 2 separately. Each run starts from the same pinned 31-slot operands and compares signed coefficient convolution with grouped signed Horner evaluation and a strict norm bound. Data has 31 retained and 30 higher coefficients per limb. The Lean leaves check these identities separately; this packet does not yet join the limbs or verify the first residual.

From the repository root, choose one of `zero`, `three`, or `two` in `tag`. The output directory must be absent and outside the checkout.
```sh
repo=$(pwd -P)
tag=zero
scratch=$(mktemp -d)
(cd "$repo"; ulimit -v 262144; timeout --signal=KILL 10s python3 -I -B \
  "$repo/ai-generated/research/sdirk8-w0-hq-stripped-tail/exact-w0-hq-stripped-tail.py" \
  --repo "$repo" --out "$scratch/result" --selector "h-dot-q-stripped-$tag")
cmp "$scratch/result/receipt.json" "ai-generated/research/sdirk8-w0-hq-stripped-tail/$tag/receipt.json"
sha256sum -c "ai-generated/research/sdirk8-w0-hq-stripped-tail/$tag/ORDER.sha256"
```
