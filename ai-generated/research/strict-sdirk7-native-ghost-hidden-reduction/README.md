# Remaining native strict SDIRK7 zero-weight candidates have at most four live clock labels

This small standard-axiom composition starts from the original
`HasOrder 7`, lower triangularity and a nonzero common diagonal
on Fin 8. The only added tableau hypothesis is the existence of a
zero physical weight. Explicit replay records are available in the
earlier packets.

`actual_any_ghost_cubic_hidden_and_nonsingular_of_replays` combines
the native visible-ghost seed payment with the native singular-front
square exclusion. It proves full cubic hiding and nonzero front κ
without adding these as inputs.

`actual_ghost_at_most_four_live_labels_of_replays` then uses the
earlier fully hidden five-live-label obstruction with the image of
precisely the nonzero-weight physical positions. This yields a cover
of cardinal at most four, even at repeated clocks; the proof does not
pool equal-clock weights or require a clock ordering. It is a reduction,
not a native no-ghost theorem. The front/rear four-live-clock branches
remain the endpoint work. Native proofs were checked against the
same pinned Mathlib / Lean 4.36.0 as their dependencies, with only
propext, Classical.choice and Quot.sound.

Direct project Lean command: build `SDIRKSevenGhostHiddenReduction.lean`
after the native singular-ghost endpoint, visible-ghost endpoint, and
hidden-branch A/A modules. No compiler proof is imported by this module.
