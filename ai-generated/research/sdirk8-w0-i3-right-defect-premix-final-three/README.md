# Stock Lean checks the physical width-15 SDIRK8 right defect

Two exact routes check all 48 candidate coefficients of the three
unpaid terminal limbs, including their three zero constants. The
three 15-slot defect limbs contain 45 new integers; the already
checked limb one is reused by name. The replay uses 3,904 scalar
products and 31 signed packed products, with no exact-division helper
calls. The packed route subtracts the two products before reducing
their radical powers; the direct route reduces them before subtraction.

Stock Lean 4.36.0 compiled the data, three separate arithmetic
leaves, the full four-limb read and the physical width-15 theorem
twice, with byte-identical build artifacts. Each numeric leaf uses
only propext, and the other three public theorems depend only on
propext, Classical.choice and Quot.sound. The width-15 comparison
uses the actual frozen defect source. It cancels the explicit X
in the polynomial ring only after transferring out of the
width-16 quotient.

This proves the physical right-defect comparison, not a separate
native marked computation or the full ten-stage exclusion.

Run the exact arithmetic replay from the repository root:

```sh
dir=ai-generated/research/sdirk8-w0-i3-right-defect-premix-final-three
out=$(mktemp -d)
sha256sum -c "$dir/SOURCE_ORDER.sha256"
(ulimit -v 262144; ulimit -t 10; exec timeout --kill-after=1s 10s \
   python3 -I -B "$dir/exact-w0-i3-right-defect-premix-final-three.py" \
   --repo "$(pwd -P)" --out "$out/replay" --selector w0-right-defect-premix-final-three)
cmp "$dir/receipt.json" "$out/replay/receipt.json"
cmp "$dir/ORDER.sha256" "$out/replay/ORDER.sha256"
sha256sum -c "$dir/PROOF_ORDER.sha256"
```
