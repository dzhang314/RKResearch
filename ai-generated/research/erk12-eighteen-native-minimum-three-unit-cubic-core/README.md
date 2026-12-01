# Actual cubic-core reduction in the minimum three-unit chart

The original width-18 real strict tableau, with `HasOrder 12` and the
stated minimum aligned/delayed/growing/visible three-unit chart data,
has four distinct living off-unit h marks. In its actual one-head frame,
the cubic pure space lies in the invariant core, and head length is at
most three. The real scalar law has been fully bound and is not an
assumption of the theorem.

Replay the one source `ERK12WidthEighteenMinimumThreeUnitCubicCore.lean`
on pinned Lean 4.36.0 and Mathlib fc4f59e after the three-unit reverse-axes
pair, the exact two real Lobatto omitted-primitive laws, and the existing
public minimum cubic-core theorem. The worker single-thread compile took
5.19 s; the printed axioms are only propext, Classical.choice, Quot.sound.

Not an ERK12 stage result. In particular, this does not exclude head
length three or the surviving length-two possibilities.
