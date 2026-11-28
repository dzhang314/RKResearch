# Native exactness of the exceptional DIRK12 field portfolio

The five independently checked prime-field tableaux are represented
by **one** literal width-17 coefficient packet over
$K=\mathbb Z/(13\cdot17\cdot19\cdot23\cdot151)$.
Its entrywise projections to the five fields are the original
published literals. The common modulus is 14,583,127.

The generator builds each field's exact graded residual flag
by row reduction, joins aligned pivot columns by the Chinese
remainder theorem, and independently rechecks the actual finite
sum, projection and scalar identities modulo the full product.
The resulting grades have dimensions
`[0,0,0,1,2,3,5,8,11,13,14,15]`. Each generated action,
silence, product and scalar check is replayed in the Lean kernel
with `decide +kernel` and the reviewed `RingFlagReplay`.
This proves all rooted conditions through order twelve, not
merely the scalar ones.

The normalized next bush defect is 3,228,965 in $K$,
with explicit inverse 11,376,936 modulo the product. Its
descendant remains a unit under every unital coefficient map.
The proof also checks the first diagonal is zero and
$24 A_{11}=1$. Thus the existential endpoint is genuinely
ordinary lower triangular with unequal diagonals and exact
rooted order twelve.

## Typed endpoints

- `RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT.exactOverDivisor`:
  let $R$ be a nonzero commutative ring of characteristic $n$
  dividing 14,583,127. The same CRT packet maps into $R$ and
  gives an exact order-twelve tableau of width 17.
- `RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT.exactAllAdmissibleFields`:
  every field inverting $12!$ has such a tableau. Use the
  already verified rational packet when $D$ is a unit. Otherwise
  write $D=D_s(14{,}583{,}127)\cdot17$ with $D_s$ dividing
  $(12!)^3$. In a field the remaining product must vanish,
  forcing its characteristic to divide the CRT modulus.

The first endpoint covers composite squarefree characteristic
divisors too, not just the five fields. Neither endpoint is a
native unbounded prime-power lift or a single universal tableau
over every ring inverting $12!$. In particular this proof does
not infer that a residue-field witness descends to a mixed
characteristic ring.

## Reproduce

`bash replay-native.sh` regenerates and compares the packet and
checks the two dependent modules plus a fresh typed audit on
pinned **Lean 4.36.0** with Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The checked declarations use only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
Separate arithmetic-only CRT checks pass Lean 4.34.1, 4.35.0,\n4.36.0 and 4.37.0-rc1 without any axioms; they are not cross-version\nchecks of the full Mathlib-backed rooted theorem.
