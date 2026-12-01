# ERK12 width 18: a nonzero foreign head mark spends a raw h-clock

The original zero-numerator relation forces every original
early row at a nonzero nonmodel head clock to be raw: a living
one cannot have its constant cleared by the true raw core.
If the raw clock were completely (h)-inactive, the literal
early head read, masked to that one clock and zero elsewhere,
is anchored and has all raw (h)-pools zero. It is itself
an exact raw-core clear, contradicting the actual head mark.
Therefore distinct such clocks inject into actual (h)-active
raw clocks by reflection. Numeric zero is charged separately.

The result applies over characteristic-zero fields with the
specified true zero relation, not just reals. In a sharp
visible head of length three, the checked raw-clock debit
gives at most one active raw label, hence at most two total
original nonmodel marks. This bypasses the all-raw
three-mark saturation chart rather than transplanting it.

Direct imports: `ERK12WidthEighteenQZeroSpreadEarlyLiving`,
`ERK12WidthEighteenQZeroR3MarkedChronology`.
Pinned Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 1.263 s;
both printed theorems use standard axioms only. The source
retains two deprecated simp spellings working at the pin.
