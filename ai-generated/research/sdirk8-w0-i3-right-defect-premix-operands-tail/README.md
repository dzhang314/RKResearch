# All four original SDIRK8 frozen-grade operands are checked

Two exact routes agree on 224 fresh signed coefficients: 16 time
coefficients for each of 14 unpaid operand limbs. The other two limbs
are referenced by name from their existing checks, not regenerated.
The receipt records 30,611 scalar products, 68 exact divisions, no
packed products, and a peak coefficient width of 490 bits.

Stock Lean 4.36.0 compiled the shared data, 14 separate low-prefix
decisions on the original source expressions, and the aggregate
coverage theorem twice with byte-identical artifacts. Each numeric
leaf uses only propext and Quot.sound; the coverage theorem also uses
Classical.choice. Checks used one core, an external 30-second time
limit and a 3 GiB resident-memory watchdog per build without changing
Lean defaults. The maximum sampled resident size was 1,853,688 KiB.

This establishes operand coverage only. The terminal signed product,
its quotient interpretation, and an independently checked marked
branch are separate.

Run the pure arithmetic replay from the repository root:

```sh
dir=ai-generated/research/sdirk8-w0-i3-right-defect-premix-operands-tail
out=$(mktemp -d)
sha256sum -c "$dir/SOURCE_ORDER.sha256"
(ulimit -v 262144; ulimit -t 10; exec timeout --kill-after=1s 10s \
   python3 -I -B "$dir/exact-w0-i3-right-defect-premix-operands-tail.py" \
   --repo "$(pwd -P)" --out "$out/replay" --selector w0-right-defect-premix-operands-tail)
cmp "$dir/receipt.json" "$out/replay/receipt.json"
cmp "$dir/ORDER.sha256" "$out/replay/ORDER.sha256"
sha256sum -c "$dir/PROOF_ORDER.sha256"
```

The separate Lean audit imports the checked leaves and coverage theorem
after those modules have been compiled.
