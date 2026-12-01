# Exact central arithmetic for the genuinely still-free common set

At total measured count `r+3`, if `O <= J` and every nonempty
remaining free set forces `|B|+|J| <= r+5`, then
`|J \ O| <= 2`. If exactly two remain, the next count
`r+4` cannot be attained by changing B alone: any residual growth
would overrun the same capacity at the next prefix while both
free clocks still wait. This is an exact cardinal arithmetic lemma,
separate from the original tableau capacity and final two-cardinal
obstruction.

Endpoints: `common_central_unseen_card_le_two`,
`common_central_two_unseen_forces_opening`. Direct public import:
`ERKNativeTwoClockEventThreshold`. Lean 4.36.0 (611c117b),
Mathlib fc4f59e5, direct `-j1` check 1.260 s. Only
`propext`, `Classical.choice`, `Quot.sound`.
