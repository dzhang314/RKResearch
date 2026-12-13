# One stock checkpoint for the SDIRK8 frozen grade

The selected (z^1) limb of premix operand zero uses the original fixed
head applied to the original strict row. Its 16 coefficients agreed in
independent direct and pushed-moment computations. Lean checked the
literal low-prefix identity on the true operand, not a fixture-only
equality, and transported it to commutative rings with (t^{16}=0).
Both source modules compiled twice with byte-identical outputs on stock
Lean 4.36.0. The two public proofs depend only on propext and Quot.sound.

This certifies just one operand limb. The other operands, final determinant,
marked path and full ten-stage exclusion are not established here.

Run from the repository root with an absent output path. For example:

```sh
dir=ai-generated/research/sdirk8-w0-i3-right-defect-premix-ht-one
out=$(mktemp -d)
sha256sum -c "$dir/SOURCE_ORDER.sha256"
(ulimit -v 262144; ulimit -t 10; exec timeout --kill-after=1s 10s \
   python3 -I -B "$dir/exact-w0-i3-right-defect-premix-ht-one.py" \
   --repo "$(pwd -P)" --out "$out/replay" --selector w0-right-defect-premix-ht-one)
cmp "$dir/receipt.json" "$out/replay/receipt.json"
cmp "$dir/ORDER.sha256" "$out/replay/ORDER.sha256"
```
