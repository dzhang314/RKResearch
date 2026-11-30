# The literal zero-top penultimate gate for weighted order eleven

Let a strict explicit `Fin 16` tableau over a characteristic-zero
field satisfy `HasBetaOrder m r` for any natural shift \(m\) and
\(r\ge11\). For an original grade-five numerical vector vanishing
on the first ten physical rows, put \(\mu_k=bA^kv\).
If the literal final weight is nonzero and \(\mu_5=0\), the
native conclusion is \(\mu_4=0\).

The proof transfers the actual taps and one-clock read to the genuine
six-row suffix using strictness. It does not replace the matrix by an
arbitrary fitted stencil. The existing finite-six zero-top path proof
only uses its explicit numerical word identities. They are supplied
here by the [weighted one-clock theorem](../erk12-weighted-eleven-native-words/README.md)
with \(m+k+1\), not \(k+1\); all coefficients needed for the read are
nonzero natural casts. From grade five, every tested word satisfies
\(5+j+k+2\le11\). There is no ordinary order hypothesis.

At shift one the [literal equality frame](../erk12-weighted-eleven-native-equality-frame/README.md)
earns the last coefficient. The [positive late existence theorem](../erk12-weighted-eleven-native-late-tap/README.md)
then splits widths sixteen into the two actual possibilities:
a true late vector sees the fifth tap, or a true late vector sees
one of the first three taps. The latter uses that on the entire
no-top late kernel both the fourth and fifth tap are zero.
Neither the positive-tap lemma nor this packet proves fourth-tap
vanishing when the fifth tap is nonzero. The visible-top \(R=3\)
and next-degree wedge, charged clock branches and Newton exit
remain separate; the height-sixteen weighted exclusion is not yet
a consequence of this file.

## Replay

Direct public imports: `ERK12BetaElevenReverseFrame`,
`ERK12BetaElevenLateTap` and
`RKCert.ReviewedNative.ERK11BudgetFiveNativeLate`.
The latter provides the exact literal suffix aliases and the
field-level six-row word lemma, not the ordinary order premise.
Load the already verified predecessor modules and pinned Mathlib
on LEAN_PATH, and run:

    lean -j1 -M2200 -o ERK12BetaElevenNoTop.olean ERK12BetaElevenNoTop.lean

The exact pinned run took 14.2 seconds on Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Both printed theorems
use only `propext`, `Classical.choice` and `Quot.sound`.
The only diagnostics were unused CharZero arguments in five
private strict-chronology helpers. No exact compiler leaves
or imported ordinary-order theorem are assumed.
