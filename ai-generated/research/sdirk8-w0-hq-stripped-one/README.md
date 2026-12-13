# Exact arithmetic and Lean replay: first radical limb of the stripped SDIRK8 dot product

The checker uses the 31-slot operands already justified in Lean. It compares coefficient convolution with grouped signed Horner evaluation plus a strict norm bound. It certifies only limb 1, split into 31 retained and 30 higher coefficients. Neither the full dot product nor the first residual is certified here.

Run from the repository root with an absent output directory outside the checkout:
```sh
repo=$(pwd -P)
scratch=$(mktemp -d)
(cd "$repo"; ulimit -v 262144; timeout --signal=KILL 10s python3 -I -B \
  "$repo/ai-generated/research/sdirk8-w0-hq-stripped-one/exact-w0-hq-stripped-one.py" \
  --repo "$repo" --out "$scratch/result" --selector h-dot-q-stripped-one)
cmp "$scratch/result/receipt.json" "ai-generated/research/sdirk8-w0-hq-stripped-one/receipt.json"
sha256sum -c "ai-generated/research/sdirk8-w0-hq-stripped-one/ORDER.sha256"
```

The executable version pins the immutable packing helper by its canonical path and its existing receipt digest. An unreleased source draft (SHA-256 `8d126bd48a12ee55045f0ed228e86def198ce6babbb029ed694bce6525974d54`) had an unresolved path and digest and was never run. The corrected source changes only those two pins. The verified run used 11,544 scalar and 817 packed multiplications, zero exact divisions, and maximum scalar/packed sizes of 1,434/90,713 bits. The Data and Checked modules were built twice with stock Lean 4.36 and the named theorems audited.
