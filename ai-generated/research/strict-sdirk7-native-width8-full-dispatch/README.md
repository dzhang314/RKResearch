# Full native strict SDIRK7 width-eight dispatch

`no_actual_width_eight_order_seven_of_replays` composes the original
`HasOrder 7 A b` at width Fin 8, lower triangularity, and the actual
common nonzero diagonal against explicit exact replay records.
There is no physical premise about which weights are zero, distinct
clocks, ordering, seed visibility, nonzero internal taps or algebraic
leaders, and the reverse method is not given ordinary order.

The proof first splits the actual statement that **all eight weights
are nonzero**. That case is sent to the existing all-live Z/Z, Z/A,
A/Z and A/A dispatcher. In the other case, the proof constructs an
actual zero-weight index and positive literal ghost count. It uses the
visible-ghost seed/first-weight payment, the singular-front paid-square
exclusion, and the nonsingular hidden cubic obstruction for five or
more actual live labels. The remaining at-most-four-label physical
cover is then exhausted by actual terminal G, live rear A, and live
rear Z, in each case with both actual front phases. The support count
uses physical nonzero-weight positions, not the effect of pooling
equal clocks.

The standard-only endpoint and the two contained dispatchers
`no_actual_four_live_width_eight_of_replays` and
`no_actual_zero_weight_width_eight_of_replays` print exactly
propext, Classical.choice and Quot.sound. Arithmetic assumptions are
record fields, not axioms or stage premises.

## Exactly two remaining closed compiler receipts

`no_actual_width_eight_order_seven_of_degree30_units` fills every
other replay slot using the already checked isolated arithmetic
leaves. Its only remaining arithmetic inputs are precisely:

    singularUnitPassed false singularUnitsZ = true
    singularUnitPassed true  singularUnitsA = true

These are the two singular-front, live-rear-A degree-30 whole-ring
unit Boolean facts (front Z and front A). Their finite inverse data,
normal-form soundness, physical nonvanishing guard and square
payment were independently checked and composed in the singular
endpoint packet; the exact Python/FLINT arithmetic does not supply
a Lean theorem of the Boolean statements by itself. The separate
closed Lean replay of the unsplit rank-60 square/cardinal unit tape
was time-boxed and is not claimed here. Neither proof of the
Boolean is imported. The checked convenience wrapper lists 80
existing compiler leaf axioms, and no sorry or singular unit leaf.
See the exact list in `axiom-receipt.txt`.

## Build order and scope

Use the project Lean 4.36.0/Mathlib pin. First make available the
public all-live baseline (1542247c), singular projection (c39056f1),
singular endpoint and full-hidden reduction (dc8df38f, dedd2c61),
four-live terminal G (6fa55692), and arithmetic rear (6473c554).
Then build the adjacent live rear-Z packet's `order.txt`, followed
by this packet's two modules in their `order.txt` order. The two
final modules took approximately 4 s and 2.5 s in the serial
direct Lean verification on cached dependencies. This packet
does not report an unconditional compiler native stage bound,
nor change the separately established mathematical minimum.
