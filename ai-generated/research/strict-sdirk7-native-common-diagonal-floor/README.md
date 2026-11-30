# Same-diagonal padding and the actual strict SDIRK7 stage floor

The earlier zero-pad tableau keeps order but sets the appended diagonal
to zero. That is **not** the padding used here. `commonDiagonalPad A n γ`
leaves each old row unchanged, including zeros in all appended columns.
Each new row has only its diagonal entry γ. The new output weights are
zero. Thus the full matrix is still lower triangular, and if the old
literal diagonal was the nonzero γ the new literal diagonal is the
identical γ. The proof includes the degenerate finite zero-width case.

Induct on the reviewed elementary column `Φ`. Old rows never see new
columns, so every original row entry of every elementary column is
unchanged. The zero appended weights then preserve the weighted column
exactly. Therefore `hasOrder_commonDiagonalPad_iff` preserves **and
reflects** the original reviewed ordinary `HasOrder p` at any p; exact
order is preserved as well. No time rescaling, grouped-clock convention,
weight sign or bound on the order of the new diagonal block is used.

`strict_sdirk_stages_gt_of_exact_exclusion` is a generic standard-axiom
transport. With the complete width-eight replay record supplied,
`strict_sdirk_order_seven_stage_floor_of_replays` gives 9≤s using only
the three standard axioms. `strict_sdirk_order_seven_stage_floor` uses
the [compiled endpoint](../strict-sdirk7-native-rank60-cache/README.md)
and inherits precisely its 86 named finite compiler leaves. Both
theorems take the literal `HasOrder 7` on a lower-triangular tableau
over a characteristic-zero field with a common nonzero diagonal, not
an abstract compressed tableau. Neither changes the mathematical
stage bound. The separate upper witness is not needed or included here.

## Build

Use the same pinned Lean 4.36.0 and Mathlib as the width-eight packet.
The public project module
`RKCert.ReviewedNative.StagePadding` must be built first if missing.
Then build the two local sources in `order.txt`, with the compiled
width-eight join on the import path. See the upstream packet for the
portable arithmetic checkpoints and precise compiler trust boundary.
No binary cache is part of this packet.
