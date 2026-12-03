# Twenty explicit stages of exact order twelve in characteristic 37

The two literal tableaux in this packet have twenty stages and are
strictly lower triangular. Each satisfies all 7,813 factorial-cleared
rooted-tree conditions through order twelve. The scaled order-thirteen
chain defects are 9 modulo 37 and 194 modulo 1369. Both defects are
units, and the second tableau reduces entrywise to the first.

Use the [20-stage construction](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md)
with fixed integers `t=4` and `r=27`. In coordinate order
`tau,s,x,z1,v,w`, the six equations have residue root
`(22,5,12,4,26,8)`. The Jacobian determinant is 12 modulo 37, and the
first Hensel lift is `(1354,301,604,1040,544,563)` modulo 1369.

The replay checks the gate denominators, clock and mass guards, decoder
pivots and literal folding divisors at the residue root by constructing
the actual tableau. They remain units at every lift. The six equations
therefore lift jointly to the 37-adic integers. The
[characteristic-29 algebraic sufficiency argument](../erk12-twenty-characteristic-29/README.md)
applies to these same gates: it uses the gate identities, factorial
denominators and causal elimination, not a real ordering. This gives an
exact order-twelve tableau over the 37-adic integers and rationals,
modulo every positive power of 37, and over every nonzero commutative
unital ring of characteristic a power of 37. The order-thirteen
defect remains a unit.

Combined by the Chinese remainder theorem with the
[29](../erk12-twenty-characteristic-29/README.md),
[31](../erk12-twenty-characteristic-31/README.md), and
[41](../erk12-twenty-characteristic-41/README.md) tableaux, this gives
exact order twelve with twenty stages in any such ring of positive
characteristic greater than one supported on those four primes.
These are upper bounds; the real stage interval remains 19–20.

## Census and replay

The separately archived distinct-site search found 96 passing tableaux
in its guarded chart. Of these, 92 fail the order-thirteen chain and
four fail the order-thirteen bush with scaled defect 23. This is a
census of the stated chart only. It is not a classification of all
20-stage methods in characteristic 37.

```sh
set -eo pipefail
sha256sum -c SHA256SUMS
prev=../erk12-twenty-characteristic-29
{ node replay.js "$prev/reconstruct.js" "$prev/hensel.js" witnesses.json
  node verify-literal.js witnesses.json
} | diff -u expected.txt -
python3 -B verify.py | diff -u expected-literal.txt -
node verify-census.js "$prev/reconstruct.js" census.json | diff -u expected-census.txt -
# Optional search regeneration:
node census.js "$prev/reconstruct.js" | diff -u census.json -
```

The first replay recomputes the gate Jacobian and the lift, rebuilds
both literal tableaux, and tests all original conditions with a
BigInt forest generator. The Python replay checks both CSVs with a
separate rooted-tree enumeration. These exact computations and the
written Hensel argument are not end-to-end Lean certificates.
