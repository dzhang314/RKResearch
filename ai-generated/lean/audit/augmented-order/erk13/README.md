# Exact order thirteen for the 29-stage explicit tableau

[`exists_29`](Audit13.log) gives one strictly lower-triangular tableau
of order thirteen **and not fourteen** over every nonzero commutative
unital ring in which \(13!\) is a unit. This certifies the existing
[29-stage construction](../../../../research/erk-signed-reverse/FACTORIAL-ORDERS-13-14.md),
not a stage minimum or the separate 28-stage pair for local rings.

The [tableau](../../../../research/erk-signed-reverse/order-13-factorial-29/tableau-13-factorial-29.json)
has denominator \(D=151187425893504000000\) dividing \((13!)^4\).
The shared integer-packet proof checks 1,616 graft pairs on 165
generators across thirteen grades. It batches branch checks from
grade eight in groups of at most four, proving that the groups
cover every index. The [two order-fourteen trees](../../../../research/erk-signed-reverse/order-13-factorial-29/witness-13-factorial-29.json)
share 23 subtree columns. Their integer balances have a linear
combination equal to \(D^{14}\), so they cannot both vanish in
the target ring. No pivot unit hypothesis is needed.

The [shared recipe](../README.md#generate-and-check-both-packets)
reproduces [20 generated modules](GENERATED-SHA256SUMS), 848,978
bytes. [Audit13.lean](Audit13.lean) checks both `exists_29` and
`noOrderNext`. The [replay receipt](REPLAY.json) records Lean/Mathlib
4.34.1 and 4.36.0, with byte-identical [audit output](Audit13.log).
Both theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`.
