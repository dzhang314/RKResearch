# One verified mixed frozen-grade SDIRK8 operand

Two exact routes agree on all 16 coefficients of the z¹ limb of the
original mixed frozen-J operand. The q0 tape needs all 16 coefficients;
q1/X needs 15 because the outside X is restored once. Lean checked the
actual operand at stock limits and lifted its low-prefix equality to any
commutative ring with t^16=0. Both modules compiled twice with
byte-identical output on Lean 4.36.0. Both public theorems depend only on
propext and Quot.sound.

This establishes just this operand limb, not the complete frozen defect,
an independent native marked check, or the ten-stage exclusion.

Run from the repository root with an absent output path:

```sh
dir=ai-generated/research/sdirk8-w0-i3-right-defect-premix-mixj-one
out=$(mktemp -d)
sha256sum -c "$dir/SOURCE_ORDER.sha256"
(ulimit -v 262144; ulimit -t 10; exec timeout --kill-after=1s 10s \
   python3 -I -B "$dir/exact-w0-i3-right-defect-premix-mixj-one.py" \
   --repo "$(pwd -P)" --out "$out/replay" --selector w0-right-defect-premix-mixj-one)
cmp "$dir/receipt.json" "$out/replay/receipt.json"
cmp "$dir/ORDER.sha256" "$out/replay/ORDER.sha256"
```
