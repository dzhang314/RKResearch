# Literal 15-stage ERK order ten in twelve small characteristics

The twelve integer tableaux in this packet give explicit Runge–Kutta
methods of exact order ten in 15 stages over every nonzero commutative
ring of characteristic dividing
`13·17·19·23·29·31·37·41·43·47·53·59`.
In particular the coefficients need no extension of the listed prime
fields. This is an upper bound, not a claim of minimality. It does not
change the real interval (14–15), the rational interval (14–16), or the
uniform factorial-localization bound.

| Prime | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 53 | 59 |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| Scaled order-eleven bush defect | 3 | 15 | 6 | 7 | 10 | 11 | 23 | 28 | 10 | 12 | 32 | 4 |

The tableaux use a split-clock decoder with a weighted-zero direction.
The coefficients `A` and `b` in each JSON file are the actual method,
with `c` independently checked as the row sum. No decoder assumption
is required to replay the literal certificates. The characteristic-13
literal was recovered by a different search from a previous unarchived
one; no byte-for-byte identity is claimed.

## Proof and replay

For each prime, two independent algorithms enumerate all 1,205
nonisomorphic unordered rooted trees through order ten.
One enumerates root forests; the other builds each order by attaching
a leaf to every vertex of the preceding order. Each verifies that the
strict lower triangular tableau satisfies the tree-factorial-scaled
order condition and that the scaled order-eleven bush defect has an
inverse. Scaling is valid because 10! is a unit in every coefficient
ring in scope. The unit defect persists in each nonzero algebra. For
mixed characteristic, apply the Chinese remainder theorem to the
selected prime tableaux entry by entry, then transfer to the given
ring. This proof does not assert higher prime-power lifts.

```sh
python3 -B verify.py tableaux-*.json
python3 -B verify_graft.py tableaux-*.json
sha256sum -c sources.sha256
```

[Root-forest replay](rooted-forest-replay.txt) · [Leaf-grafting replay](leaf-graft-replay.txt)

This checkpoint is independently verified exact arithmetic, not yet a
Lean certificate. See the [existing coefficient-field constructions
and density result](../erk10-fifteen-prime-density/README.md) for
complementary prime-field and algebraic-extension bounds.
