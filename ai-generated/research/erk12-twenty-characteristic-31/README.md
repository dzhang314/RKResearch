# Twenty explicit stages of exact order twelve in characteristic 31

The literal tableaux in this packet have twenty stages and are strictly
lower triangular. Each satisfies all 7,813 denominator-cleared
rooted-tree conditions through order twelve. Their scaled order-thirteen
chain defects are 27 modulo 31 and 802 modulo 961, respectively. Both
defects are units, and the second tableau reduces entrywise to the first.

Use the [20-stage real topology](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md)
with the free integer parameters `t=21` and `r=10`. In the coordinate
order `tau,s,x,z1,v,w`, the six-gate residue root is `(23,16,24,20,2,19)`.
The Jacobian determinant is 7 modulo 31, and the first Hensel lift is
`(860,729,303,51,560,298)` modulo 961.

The gate denominators, clock and mass guards, decoder pivots and
literal folding divisors are units at the residue root. Multivariate
Hensel lifts the six equations to the 31-adic integers and hence to
each reduction modulo a power of 31. The
algebraic sufficiency argument used for the
[characteristic-29 construction](../erk12-twenty-characteristic-29/README.md)
applies: it uses the gate identities, paid scalar denominators, and
causal linear elimination, not the original numerical parameter
values or a real ordering. Thus the 20-stage upper bound also holds
over the 31-adic integers and rationals and modulo every positive
power of 31. The order-thirteen chain defect stays a unit.

## Consequence for finite characteristic

Every nonzero commutative unital ring of characteristic \(31^m\)
inherits the coefficient identities and the unit defect along its
canonical unital map from \(\mathbb Z/31^m\mathbb Z\). The same applies to
the [29](../erk12-twenty-characteristic-29/README.md) and
[41](../erk12-twenty-characteristic-41/README.md) constructions. If the
characteristic is any integer \(n>1\) with no prime factors outside
\(\{29,31,41\}\), combine the prime-power tableaux entrywise by the
Chinese remainder theorem over \(\mathbb Z/n\mathbb Z\). The common
unit defect on the order-thirteen chain stays a unit, and its
canonical image in the coefficient ring does too. This gives exact
order twelve with twenty stages over every such ring, without any
field or reducedness assumption.

These are upper bounds, not claims of minimality. The real stage
interval remains 19–20. The finite witnesses are checked by exact
arithmetic; the higher lifts and Chinese remainder argument are
written proofs, not end-to-end Lean certificates.

## Replay

    sha256sum -c SHA256SUMS
    prev=../erk12-twenty-characteristic-29
    { node replay.js "$prev/reconstruct.js" "$prev/hensel.js" witnesses.json
      node verify-literal.js witnesses.json
    } | diff -u expected.txt -
    python3 -B verify.py | diff -u expected-literal.txt -

The first replay recomputes the gate derivatives, Hensel step, and
literal rows, then checks the stored tableaux with an independent
BigInt forest generator. The Python replay directly checks the CSVs
using a separate rooted-tree enumerator.
