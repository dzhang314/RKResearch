# Twenty explicit stages of exact order twelve in characteristic 29 and over the 29-adics

The literal tableaux over the prime field and modulo 841 satisfy all
7,813 denominator-cleared rooted-tree conditions through order twelve.
Both are strictly lower triangular, and the second reduces to the
first. The cleared order-thirteen chain defects are respectively 15
and 421, both units. The prime-field tableau works over every field
extension of the prime field.

This uses the topology of the [20-stage real construction](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md),
but sets its two free parameters to the integers `t=20` and `r=12`.
In the coordinate order `tau,s,x,z1,v,w`, the residue root is
`(3,21,14,28,17,12)`, with the regular receivers again `v=z3,w=z2`.
Its first lift is `(670,340,130,405,510,737)` modulo 841.

The six rational gate functions are regular at the residue root:
the clock separations, decoder pivots, reverse-support masses, top
correction pivots and literal folding divisors are units there. The
first-order differences at 29 times the coordinate vectors recover
the Jacobian over the prime field; its determinant is 21. Multivariate
Hensel lifting gives a root over the 29-adic integers and compatible
reductions modulo every positive power of 29. The algebraic
sufficiency argument in sections 2–4 of the real construction
depends on the gate identities, literal triangular elimination and
the unit guards, not on the original numerical choice of the two
parameters or on a real ordering. Thus the lifted tableau has order
twelve over the 29-adic integers, their fraction field, and each
reduction. Its order-thirteen chain defect remains a unit by
reduction modulo 29.

These are upper bounds, not minimum-stage claims. The two finite
literal checks are independent of Hensel lifting and of the
sufficiency argument. No end-to-end Lean check is claimed.

## Replay

    sha256sum -c SHA256SUMS
    node reconstruct.js > reconstructed.jsonl
    python3 -B verify.py reconstructed.jsonl | diff -u expected.txt -
    node hensel.js > hensel-replayed.json
    diff -u hensel-exact.txt hensel-replayed.json
    python3 -B determinant.py < hensel-replayed.json

The Python checker enumerates the rooted-tree shapes independently
of reconstruction. Every finite certificate here uses exact
modular arithmetic.
