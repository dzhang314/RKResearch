# Lower bounds and proof fields

The table lists ERK / DIRK / strict SDIRK for each order. Rings are nonzero commutative unital rings; strict SDIRK uses a unit common diagonal at this level. The field column ranges over all characteristic-zero fields, not just subfields of the reals.

| Order | Any commutative ring | Any characteristic-zero field | Any ordered field, including ℝ |
|---:|:---:|:---:|:---:|
| 1 | 1 / 1 / 1 | 1 / 1 / 1 | 1 / 1 / 1 |
| 2 | 2 / 1 / 1 | 2 / 1 / 1 | 2 / 1 / 1 |
| 3 | 3 / 2 / 2 | 3 / 2 / 2 | 3 / 2 / 2 |
| 4 | 4 / 3 / 3 | 4 / 3 / 3 | 4 / 3 / 3 |
| 5 | 6 / 4 / 5 | 6 / 4 / 5 | 6 / 4 / 5 |
| 6 | 7 / 5 / 6 | 7 / 5 / 7 | 7 / 5 / 7 |
| 7 | 9 / 7 / 8 | 9 / 7 / **9** | 9 / 7 / **9** |
| 8 | 11 / 8 / 10 | 11 / 8 / **11** | 11 / 8 / **11** |
| 9 | 12 / 10 / 13 | 13 / 10 / 13 | 13 / 10 / 13 |
| 10 | 14 / 11 / 15 | 14 / 11 / 15 | **15** / 11 / 15 |
| 11 | 17 / 13 / 18 | 17 / 13 / 18 | 17 / 13 / 18 |
| 12 | 18 / 15 / 21 | 18 / 15 / 21 | **19** / 15 / 21 |
| 13 | 21 / 18 / 25 | 21 / 18 / 25 | 21 / 18 / 25 |
| 14 | 23 / 20 / 28 | 23 / 20 / 28 | 23 / 20 / 28 |
| 15 | 26 / 23 / 32 | 26 / 23 / 32 | 26 / 23 / 32 |
| 16 | 28 / 25 / 36 | 28 / 25 / 36 | 28 / 25 / 36 |
| 17 | 31 / 28 / 41 | 31 / 28 / 41 | 31 / 28 / 41 |
| 18 | 33 / 30 / 45 | 33 / 30 / 45 | 33 / 30 / 45 |
| 19 | 36 / 33 / 50 | 36 / 33 / 50 | 36 / 33 / 50 |
| 20 | 38 / 35 / 55 | 38 / 35 / 55 | 38 / 35 / 55 |

Every real statement in the last column transfers by real-closed-field theory: for a fixed order and stage count the question is a finite rational-polynomial feasibility problem. The proof itself can still use properties of the reals. Neither real nor ordered feasibility implies an unordered characteristic-zero lower bound. The ring column uses uniform proofs and is not a claim that the stronger characteristic-zero bounds have counterexamples in positive characteristic.

- [Shared chronological ERK and DIRK bound](../research/DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends): the ordinary ERK entries at orders 13–20 follow over every nonzero commutative unital ring. The sharper rank estimate is a written proof, not a new Lean certification.
- [Strict SDIRK order eight in characteristic zero](../research/sdirk-eight-width-ten-no-positive-diagonal-valuation-at-786433/README.md): at least eleven stages. The [coefficient-domain transfer](../research/sdirk-eight-coefficient-domain-transfer/README.md) proves the same floor for every nonzero characteristic-zero commutative ring, without a unit hypothesis on the diagonal, and for fields in all but finitely many characteristics. The bound matches the real Lean-certified construction. The lower proof is exact but not fully formalized; the uniform arbitrary-characteristic floor remains ten.
- [Strict SDIRK order seven in characteristic zero](../research/strict-sdirk7-eight-complete/README.md): the full mathematical proof requires at least nine stages, with no assumption on which weights are zero. The universal arbitrary-ring floor remains eight.
- [Strict SDIRK order seven over the prime field of order 19](../research/strict-sdirk7-eight-stage-face/README.md): at least nine stages there and over rings admitting a unital map to it. This does not change the universal eight-stage floor.
- [Ketcheson's caterpillar stage bound](https://github.com/ketch/rk-stage-bounds/blob/main/Palomar/OrderNine/Challenge.lean): at least thirteen stages at order nine over every characteristic-zero field, proved in the associated [external Lean solution](https://github.com/ketch/rk-stage-bounds/blob/main/Palomar/OrderNine/Solution.lean). This improves the characteristic-zero column independently of the real proof. More generally it applies over a nonzero characteristic-zero commutative unital ring by localizing at the nonzero integers, then taking a maximal residue field of that nonzero rational algebra. The order conditions and strict triangularity survive both maps. The arbitrary-characteristic floor remains twelve; no independent replay of the external Lean certificate is claimed here.
- [Order-ten ERK over ordered fields](../research/erk10-real-minimum-dispatch/README.md): at least fifteen stages. The real proof is a complete case split with exact arithmetic certificates; the whole lower bound is not yet a single Lean theorem. The 15-stage real witness is certified in Lean.
- [Order-eight ERK over arbitrary nonzero rings](../research/erk-eight-char11/README.md): eleven stages are necessary. The [paid-field proof outside characteristic 11](../research/erk-eight-finite/README.md) and the characteristic-11 proof exhaust all residue fields. Passing to a maximal quotient preserves the order equations and triangular shape. The [complete lower theorem](../research/erk8-universal-native-floor/README.md) is checked end to end in Lean/Mathlib 4.36.0, including the maximal-quotient transfer.
- [Order-sixteen ERK over every ordered field](../research/erk16-real-stage-floor26/README.md): at least 26 stages, by written real exclusion with exact polynomial checks and transfer via real closure.
- [Order-sixteen ERK over arbitrary nonzero commutative rings](../research/erk16-arbitrary-ring-floor25/README.md): at least 25 stages. The factorial-cleared tall-tree equation makes every required small denominator a unit; the proof excludes 24 stages in every possible residue characteristic. This strengthens the earlier [characteristic-zero proof](../research/erk16-unordered-characteristic-zero-floor25/README.md) and [162-prime verification](../research/erk16-order16-characteristics-below-1000-floor25/README.md), and is not yet formalized end to end in Lean.
- [ERK orders 17 and 18 over arbitrary nonzero rings](../research/erk-written-orders-seventeen-eighteen-paid-floors/README.md): at least 27 and 28 stages, respectively. The universal Lean ERK8 lower bound now excludes the short provider in the separated grade-eight proof. The new higher-order bounds use this theorem but are not yet formalized end to end.
- [Transfer from separated stage residuals](paid-beta/separated-pure/README.md): the ERK lower bounds at orders 17–20 in characteristic zero are 27, 28, 30, and 31. These four floors now also hold over every nonzero commutative ring, by the preceding extension at orders 17 and 18. This does not change the ordered-field bounds.
- [Weighted explicit stage bound](paid-beta/07-WEIGHTED-DETECTOR-STAGE-BOUND.md) and [order-eleven refinement](paid-beta/08-ORDER-ELEVEN-THRESHOLD.md): effective order \(r\ge11\) requires at least \(\lceil3r/2\rceil\) stages through the last contributing coefficient. For ordinary explicit methods this raises order 11 to 17 in all columns and supplied the earlier arbitrary-ring order-16 floor of 24. The [unrestricted characteristic-zero order-11 floor](../lean/evidence/erk11-native-unrestricted-floor/README.md) now has an end-to-end Lean/Mathlib 4.36.0 certificate. The arbitrary-ring transfer and order-16 sharpening are stated here as mathematical proofs.
- [Odd explicit orders from 13 onward](paid-beta/06-ODD-EXPLICIT-STAGE-BOUND.md): order \(2d+1\) requires at least \(3d+2\) stages for \(d\ge6\) over all nonzero commutative unital rings. This raises the arbitrary-ring bounds at 13, 15, and 17, and the characteristic-zero bounds at 13 and 15. The new proof is not yet formalized in Lean.
- [All-ring ERK lower bound: fifth-degree surplus](paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md) and [doubling surplus](paid-beta/02-PAID-DOUBLING-SURPLUS.md): the stronger entries at orders 10–20 are proved algebraically and have not yet been formalized in Lean.
- [Finite paid-field ERK argument at orders 18 and 19](paid-beta/03-PAID-ORDER-EIGHTEEN-NINETEEN.md): the original proof gives 27 and 29 stages, respectively; both are superseded by the stronger entries above.
- [Paid order-14 ERK argument](paid-beta/04-PAID-ORDER-FOURTEEN.md): the arbitrary-ring floor matches the characteristic-zero value of 21. The proof uses two chronological root tests and an exact integer norm certificate.
- [Order-twelve ERK over ordered fields](../research/erk12-eighteen-last-minimum-complete/README.md): at least nineteen stages. The written case analysis is supported by exact finite replays and Lean checks of components, not a single native lower theorem. The unordered characteristic-zero and uniform arbitrary-ring floors remain eighteen.
- [Paid order-12 ERK proof](paid-beta/05-PAID-ORDER-TWELVE.md): ranks, physical stage order and the exact exceptional-prime calculation give the characteristic-zero floor of 18 over every nonzero commutative unital ring.
- [Rational DIRK order ten](../research/causal-profile-reduction/dirk-order10-rational-lower-twelve.md): at least 12 stages over the rationals and every commutative coefficient ring embedded in them. The real minimum is exactly 11, so neither of the two field columns changes. The full rational lower-bound proof includes mathematical steps that are not yet formalized in Lean.
- [Unrestricted DIRK order thirteen](../research/dirk13-real-eighteen-lower/README.md): at least 18 stages over the reals and every ordered field, by exact signed chronology. The [all-tests audit](../research/dirk13-characteristic-zero-eighteen-lower/README.md) extends this to every characteristic-zero field and nonzero commutative ring of characteristic zero. The lower bound now also follows in arbitrary characteristic from the word-rank proof below.
- [General Lean DIRK word bound](../lean/RKCert/ReviewedNative/Chronological/DIRKWordThirdGainClosed.lean): the word-only floors at orders 12–20 are 15, 18, 20, 23, 25, 28, 30, 33 and 35 over every nonzero commutative unital ring. This includes the [unified early-rank proof](../research/DIRK-EARLY-GAINS.md#count); no older rooted surplus is charged again.
- [Grade-six DIRK surplus for linear word order](../research/DIRK-SIXTH-SURPLUS.md): over every nonzero commutative unital ring, orders 12–14 force at least 15, 18 and 19 stages using only time-dependent linear word conditions. The real minima and previous order-14 real floor are unchanged. These are written bounds with exact scalar checks.
- [Cumulative DIRK rank gain](../research/DIRK-GRADE-SEVEN-SHARED-SOURCE.md#the-new-balanced-count): the written proof gives 21, 23, 26, 28, 31 and 33 stages at orders 15–20 over every nonzero commutative unital ring, using only time-dependent linear word conditions. The earlier grade-six surplus is not automatically additive.
- [Earlier DIRK double-gain theorem](../research/DIRK14-PRIMITIVE-CORE.md#consequence-for-dirk-stage-counts): the shifted obstruction pays the later individual rank steps used in the cumulative theorem. The older unconditional Lean word certificate is unchanged.
- [Characteristic-zero DIRK refinement](../research/DIRK14-PRIMITIVE-CORE.md#an-additional-stage-at-every-even-order-from-fourteen): the extra reflected dimension raises the lower bounds to 23, 28 and 33 at orders 16, 18 and 20 over characteristic-zero fields and nonzero commutative unital rings of characteristic zero. This is a written proof, not a new Lean certificate.
- [Paid DIRK grade-six argument](paid-beta/DIRK-PAID-GRADE-SIX.md): raises the arbitrary-ring lower bound by one for every order from 12 onward, matching the characteristic-zero entries at 12 and 13.
- [Order-fourteen DIRK over ordered fields](../research/dirk14-coefficient-domains/README.md): at least 20 stages by transfer of the real written proof. The separate word argument above now gives 20 uniformly over all coefficient domains.
- [Paid DIRK order-fourteen proof](paid-beta/DIRK-PAID-ORDER-FOURTEEN.md): 19 stages over every nonzero commutative unital ring. The proof uses physical stage order and the two previously checked ERK norms.
- [Paid DIRK proof at orders 18 and 19](paid-beta/DIRK-PAID-ORDERS-EIGHTEEN-NINETEEN.md): 25 and 27 stages over every nonzero commutative unital ring, matching the characteristic-zero floors.
- [Paid DIRK order-twenty proof](paid-beta/DIRK-PAID-ORDER-TWENTY.md): 28 stages over every nonzero commutative unital ring. The proof combines the flat-band theorem with chronological separation on the first two off-support receivers.
- [Characteristic-zero arguments](characteristic-zero/README.md)
- [Ordered-field arguments and transfer](ordered-fields/README.md)
- [Proofs using the reals](real-proofs/README.md)
- [Conditional and construction-family exclusions](conditional/README.md)
- [Lean certificates](../lean/README.md)

- [Supporting proof dependencies and historical derivations](proof-dependencies/README.md)
