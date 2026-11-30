# Actual ERK12 sharp full annihilator escapes its clock

For the strict original explicit `Fin 18` tableau, actual reviewed
`HasOrder 12` and measured f₆=7 imply the literal W=Ann(E₆) is
noninvariant under both the ordinary clock C and its reflection
Y=I−C. This is the [written lagged debit](../erk12-eighteen-invariant-backward-lagged-exit/README.md)
specialized to its actual sharp native width branch. There is no
hypothesis on zero-weight locations, sign, active raw clocks, or
ordinary order of any reflected tableau.

The [native rank ingress](../erk12-eighteen-native-rank-ingress/README.md)
gives W=back₄=primitiveBack₄ of rank four, and the actual previous
back₃ of rank three. Its genuine advance by Aᵀ is in W. For any two
such subordinate finite subspaces the reusable algebra theorem
`finrank_sup_map_lagged` is

    dim(U + TU) + dim(U₀) ≤ 2 dim(U)   if U₀ ⊆ U and TU₀ ⊆ U.

Restricted rank-nullity on U₀ and U bounds the difference of their
images, and TU₀ belongs to the intersection of U with its image.
This gives dim(W+AᵀW)≤5, before adjoining any other source.

Assume reflected clock invariance and take the **actual small target**

    Z = W + AᵀW + span(reflectedStageRow A b 5).

Its dimension is at most six. The true monomial-credit recursion
gives primitiveBack₅ ⊆ Z: the clock part is in W by the assumed
invariance; the reflected residuals with indices 0–4 already sit
in primitiveBack₄, and the index-5 residual is the one extra literal
source. The previously checked primitive theorem therefore pays
**every** reflected input polynomial of degree at most five in
this Z. The actual reflected scalar moments and the fact that W
kills constant ones give at least three failed physical clock blocks.
The ordered Hermite gain in exactly Z then requires dim Z≥4+3=7,
contrary to the actual cap. In the last transport C-stability
would make the same W stable under I−C by subtraction.

Noninvariance of the whole room alone does **not** exclude a nonzero
localized row in it. The actual hP₃ representation and the resulting
root-count test are separate structural steps. No native width-18
exclusion or new mathematical stage bound is asserted here.

Build `order.txt` on the same pinned Lean/Mathlib 4.36.0 after the
public native rank/pure-ghost prerequisites (the public
`RKCert.ReviewedNative.ReverseClockGain` is already in that audited
build). No additional public project leaf or external arithmetic
replay is needed. The source compiled warning-free, with only the
three standard axioms for all printed results. The binary output is
not part of this packet.
