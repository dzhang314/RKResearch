# Stock Lean certificate for the chronological donor solve

The actual donor solver in "erk11-seventeen-double-real/primitives.py" does not overwrite the prior pivot columns of its stored augmented matrix. It changes only receivers and columns strictly after the current pivot, including the augmented right-hand side. Reading the old stored entries as still-live lower-triangular coefficients would make a purported formal proof of the physical adjoint wrong.

"DonorSolve.lean" formalizes this exact storage convention. "masked_rawStep" gives the pointwise sound relation to an ordinary full row shear. "literal_donor_solve" shows that guarded unswapped forward pivots and the literal backward substitution equations imply every original **inhomogeneous** row equation. The scalar structure is the stock Lean commutative-ring interface with per-pivot reciprocal witnesses; no global field or nonzero assumptions on unrelated coefficients are used.

First compile "PrefixRankAlgebra.lean" from the sibling native-prefix-rank packet to an olean directory; then add that directory to LEAN_PATH and check "DonorSolve.lean". Both files were checked together on stock Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The printed axioms are only propext, Classical.choice, and Quot.sound. This packet does not yet bind any specific physical donor, pivot or root residual register.
