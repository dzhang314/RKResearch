# Constructions

| Order | ERK | DIRK | Strict SDIRK |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 1 | 1 |
| 3 | 3 | 2 | 2 |
| 4 | 4 | 3 | 3 |
| 5 | 6 | 4 | 5 |
| 6 | 7 | 5 | 7 |
| 7 | 9 | 7 | 9 |
| 8 | 11 | 8 | 11 |
| 9 | [13](#explicit-order-nine) | 10 | [**13**](../research/sdirk-nine-thirteen-real-upper/README.md) |
| 10 | 15 | [**11**](../lean/RKCert/ReviewedNative/DIRKOrderTenElevenReal.lean) | 17 |
| 11 | **17** | [**13**](../research/dirk11-thirteen-native-real-minimum/README.md) | 20 |
| 12 | [20](../research/erk12-f9-offmesh-interleaved-repeat-twelve/README.md) | **15** | 23 |
| 13 | 23 | **18** | 26 |
| 14 | 26 | 21 | 30 |
| 15 | 31 | 24 | 34 |
| 16 | 34 | 27 | 38 |
| 17 | 38 | 30 | 43 |
| 18 | 42 | 34 | 48 |
| 19 | 46 | 38 | 54 |
| 20 | 51 | 42 | 59 |

We seek constructive witnesses over the **real algebraic numbers**, and over **the rationals** wherever a rational witness is verified. A real algebraic label does not assert that rational coefficients are impossible. The [13-stage strict SDIRK9 construction](../research/sdirk-nine-thirteen-real-upper/README.md) attains the lower bound over the reals. Its [finite-field and local-ring specializations](../research/sdirk-nine-thirteen-finite-fields/README.md) are also sharp in the listed domains. The earlier [literal 14-stage strict SDIRK9 construction](real-algebraic/sdirk14-order9-movable-double-merge/README.md) includes its defining equations, certified real root, actual tableau, and all-rooted-condition replay.

- [Exact 18-stage real-algebraic DIRK order thirteen](../research/dirk13-eighteen-repeated-pair-real/README.md), a new reproducible witness matching the lower bound. The separately documented [22-stage rational tableau](../research/dirk13-twenty-two-half-trapezoid/README.md) remains valid over every nonzero commutative ring inverting 13!.
- [Exact 17-stage real-algebraic ERK of order eleven](../research/erk11-seventeen-double-real/README.md), matching the lower bound.
- [Exact eleven-stage real DIRK order ten](../lean/RKCert/ReviewedNative/DIRKOrderTenElevenReal.lean) and [exact thirteen-stage real DIRK order eleven](../research/dirk11-thirteen-native-real-minimum/README.md): both native theorem statements pair the unconditional lower bound with literal exact-order witnesses; the latter also verifies exact-width classification. These are real results, not rational-coefficient constructions.
- [Exact fifteen-stage order-twelve real-algebraic DIRK](../research/dirk12-fifteen-midpoint-real-upper/README.md)
- [Rational constructions and fixtures](rational/README.md)
- [Real algebraic constructions](real-algebraic/README.md)

## Explicit order nine

The real upper bound of 13 uses the [Moenius algebraic construction](https://doi.org/10.5281/zenodo.23874041). His [asymptotic paper](https://doi.org/10.5281/zenodo.24887326) (p. 21 and ref. [11]) reports a Lean kernel check for existence of 13 stages at order at least nine. We have not independently replayed that external certificate here. The [14-stage rational construction](../research/erk9-fourteen-native-upper/README.md) has a replay in this repository.
