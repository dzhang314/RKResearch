# The actual four-live-clock Legendre leader never vanishes

Given original `HasOrder 7 A b`, lower triangularity, a common
nonzero diagonal and any cover of at most four nonzero-weight
clock labels on Fin 8, `actual_four_clock_D_leader_ne` earns
D₃(z) ≠ 0 at z = 1/γ. This holds in characteristic-zero fields
without signs, a rear phase, or a distinct-clock assumption.

The paid support pencil from the prior native packet has a
nonzero coefficient pair (α,β) and vanishes on every live clock.
The true terminal clock is z−1 and its weight is nonzero.
If D₃(z) = 70 L₃(z,z−1) vanished, the short exact Bézout
identity `legendre_terminal_coprime` would force L₄(z,z−1) ≠ 0,
so the paid terminal value would force β = 0. Then α ≠ 0
would make L₃ vanish at every actual nonzero-weight clock.

The ordinary seven bush moments pay the true cubic square:

    sum_i b_i L₃(z,z c_i)^2 = z^6 / 7.

The code expands the square using (1, -24, 204, -760, 1380,
-1200, 400) in ascending degree, then pays all seven moments.
A purely cubic support pencil would make the same true sum
zero. Thus no actual tableau can lie on the formal zero-leader
slices z=2 or z²−10z+10=0, in either live reverse phase or G.
This is a physical exclusion, not removal of an unverified
generic leader from an elimination.

The module uses the previous `SDIRKSevenFourClockRearCuts` and
the project Lean 4.36.0/Mathlib pin. Checked axiom list: only
propext, Classical.choice and Quot.sound. No finite compiler leaf.
