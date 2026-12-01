# Two protected living slots debit the full separated h-pool count

Let the input be supported on a finite actual physical slot
set S, containing two known nonzero ordinary weights at
distinct clocks, and assume its separate ordinary pools vanish.
Then the number of nonzero h pools plus two is at most |S|.
Neither protected coordinate value is required to be nonzero.

The proof separates raw slots R and living slots L. The
h pool sites are covered by raw labels and by the clocks T
of nonzero weighted physical taps. Ordinary balance gives
2|T| ≤ |L|. For |L| ≥ 3 this pays |T|+2 ≤ |L|; if
|L|=2, both protected labels are distinct, so T is empty.
This is literal in the original clock and needs no ordinary
order or sign assumption.

Compile `ERK12NativeProtectedPoolSlotDebit.lean` after the
public `ERK12ProtectedClockPools`. Direct pinned Lean 4.36
reports only propext, Classical.choice, and Quot.sound.
