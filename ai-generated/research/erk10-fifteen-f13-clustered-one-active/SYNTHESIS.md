# Complete guarded six-site `F13` census

There is no 15-stage order-ten method in this five-row pure
opening architecture over the prime field `F13` when the ten
high rows have **all ten clocks nonzero and exactly six distinct clock values**,
**all physical high weights nonzero**, and **the unique endpoint
clock \(x=1\) at the first reverse row**. This is not a lower bound for
all tableaux of width 15, all residue extensions, or even all
six-site tableaux with unscored stages.

The known short-word tests and paid plateau theorem give
\(K\mathbf{w}=Y\mathbf{w}\) and the three-dimensional defect cap. The unique
first endpoint has zero in every graded defect, so five
positive probes kill all other five label aggregates through
grade four. The scalar support census forces the exact seven
scalar sites, including the opening origin, and the five
positive probes used in every packet.

There are exactly four repeat slots among the five nonendpoint
ordinary labels, and a grade-two supported label must use at
least one. The possible support sizes and closures are:

| Supported ordinary labels | Complete remaining check |
|---|---|
| 0 | \((K-Y/2)Y\mathbf{w}=0\) on the strict tail with invertible diagonal implies \(Y\mathbf{w}=0\), contradicting live nonendpoint weights. |
| 1 | All four repetitions, all initial same-/different-label grade-three contacts, and the actual one-line grade-four quotient; no row 7. |
| 2, both paired | Two extra dormant pairs or one dormant triple, both excluded by local responses. |
| 2, some higher multiplicity | Active triple+pair+dormant pair, two active triples, or active fourfold+pair, both chronology orientations as needed; no row 6. |
| 3 | Four pairs with one dormant, or triple+two active pairs, covered with repeated/zero ratios allowed at the triple. |
| 4 | Four active pairs and one ordinary singleton; no row 8. |

A reduction of any `Z13` tableau satisfying these exact
assumptions **in its reduction** is therefore excluded as
well. If that reduction has zero scores, high zero clocks,
a repeated endpoint, more nonzero labels, smaller stage width,
or a different architecture, this ledger alone does not apply.
No `Z13` upper changes. Cases over `Z2` and `Z3` are
separately impossible at order ten regardless of stage count:
their normalized size-\(p\) bush gives \(p\,\mathbf{b}^T\mathbf{c}^{\odot(p-1)}=1\).
This separate integrality observation does not rule out
fraction-field methods over `Q2` or `Q3`.

Packets: [scalar and higher support](../erk10-fifteen-f13-clustered-six-high/README.md), [two pairs](../erk10-fifteen-f13-clustered-two-pairs/README.md), [higher two-support multiplicities](../erk10-fifteen-f13-clustered-two-heavy/README.md), and [one support](README.md).
