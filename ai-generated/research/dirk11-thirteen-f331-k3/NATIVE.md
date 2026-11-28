# A native width-13 DIRK11 witness in characteristic 331

The theorem `RKResearch.Certified.DIRK11ThirteenF331.exact_over_char331`
gives a lower-triangular tableau of exact order 11 over any **nonzero
commutative ring of characteristic 331**. It uses the [literal
F331 array](tableau.json) and the canonical coefficient map to the
target ring. The first diagonal is zero and the second is a unit
(its product with 212 is one). The order-12 normalized bush defect
is 125 with inverse 143, and stays nonzero after this map.
This is an upper bound, not a claim of minimality in characteristic 331.
It does not assert a characteristic-zero or real construction.

The complete rooted conditions are obtained from a reviewed integer
residue flag with dimensions `[0,0,0,1,2,3,5,7,9,10,11]`. The kernel
checks all required actions, primitive defects, products, silence
conditions, and scalar moments. It also checks the actual order-12
obstruction and the two literal diagonal receipts.

`bash replay-native.sh` regenerates and compares the finite flag
data, builds the pinned proof, and rechecks a separately typed
import. The full theorem checks on **Lean 4.36.0** and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with only the standard
Lean axioms. Independent arithmetic-only checks passed Lean
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
