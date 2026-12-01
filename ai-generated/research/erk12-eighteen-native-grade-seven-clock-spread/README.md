# Original grade-seven rank and clock spread

Under strictness, original ordinary `HasOrder 12`, and sharp
`WidthPureRank A 6 = 7` on `Fin 18`, the literal tree bank `E_7`
has dimension 15 and is exactly `E_6 + C E_6`, where `C` multiplies
by the original clock. This requires neither a retained quotient, a
zero-weight assumption, nor any delayed-model relation. It does not
assert a width-18 exclusion.

The original previous bank has rank 14. Its original-clock
noninvariance follows from that of its row annihilator, so the paid
clock spread has rank at least 15. The actual paid reverse grade-three
row bank, already of rank three, annihilates `E_7` because the
original grade accounting is `7 + 3 + 2 = 12`. This proves the
rank-15 cap and equality. No ordinary order on a quotient or a
reversed tableau is inferred.

Compile `ERK12WidthEighteenGradeSevenClockSpread.lean` after public
`ERK12WidthEighteenReverseBand`. Verified by one direct Lean 4.36.0
thread with the project Mathlib pin. The theorem reports only
`propext`, `Classical.choice` and `Quot.sound`.
