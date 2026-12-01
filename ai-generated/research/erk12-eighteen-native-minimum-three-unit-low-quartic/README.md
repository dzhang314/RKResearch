# Minimum one-spare quintic and four-mark quartic exits

On the untouched width-18 tableau in the stated minimum aligned,
delayed, growing and visible chart, the original terminal-zero
E5 annihilator equals the five paid h moments plus one spare line.
The spare can be chosen to vanish on **all** internal raw coordinates.
Both original h-weighted quartic reads v and Yv admit this same spare.
At least six internal raw active labels identify their polynomial
relation: their h-band coefficients are P and XP. The spare would need
to localize on an original clock if its affine coefficient were nonzero;
the original E5 no-localized-row result rules that out. With four actual
living nonunit active h marks, the resulting cubic P is zero.

This argument does not assume a seventh off-unit score. It gives pointwise
h-silence of every clock-stable paid quartic core, excludes head length
three given cubic-core membership, and excludes head length two with
F4 rank three. The field-generic `FourMarks` theorems still take their
four actual mark witnesses explicitly. The real three-unit dispatcher
that supplies those witnesses is a separate follow-on; no general native
ERK12 floor is claimed here.

Pinned Lean 4.36.0, Mathlib fc4f59e, direct source order:
1. ERK12WidthEighteenMinimumQuinticOneSpare (actual raw row fit).
2. ERK12WidthEighteenMinimumQuinticPairedSilence (one-spare, no-localized
   row, and existing rank-three score interfaces).
3. ERK12WidthEighteenMinimumThreeUnitLowQuarticExit (paired silence
   and existing public minimum rank-two small quartic).
Exact single-thread worker times: 2.18, 1.53, 1.48 seconds. All
printed axioms are only propext, Classical.choice, Quot.sound.
