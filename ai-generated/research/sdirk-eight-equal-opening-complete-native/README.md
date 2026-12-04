# Complete native exclusion of equal normalized openings on the original all-dirty nine-edge chart

Over any characteristic-zero field, consider an ordinary order-at-least-eight
tableau whose stage matrix is lower triangular with a common nonzero diagonal.
Suppose it has the original nine-edge physical frame (hence width ten) and
every individual quadratic stage defect is nonzero. The two normalized
openings at the ordinary and signed reverse ends must be distinct.
The Lean endpoint actual_openings_distinct needs no supplied fit, sign,
rank, fourth-clock separation, or occupancy premise.

The previously verified scale and carrier dispatcher extracts E=G=N=0
on the only surviving equal-opening case. Here N is the literal cubic
trace. The first two equations force the degree-284 opening-axis
polynomial to vanish, after canceling the paid separation from u=2.

Coincidence of the forward and reflected fourth clocks makes their
discriminant vanish. In the centered moments s=S−2J, t=T−S+J, the
polynomial identity

    4N − N′ = (2 q₂ J + 3 q₃ s)(s² − 4tJ)

shows that G=N=0 forces N′=0. This identity is homogeneous and remains
valid at J=0. It removes T from the numerical proof. The substitution is
made before the residue proof; the residue calculation does not assume G.

The opening-axis polynomial keeps its full degree at 17. In the
residue algebra cut out by that polynomial and the monic E relation,
the literal N′ has a kernel-checked inverse. The two largest literal
inputs use separate g-coefficient identities; the lower-degree products
use single bounded signed packing identities. To keep the root checks
bounded, the five nonleading coefficients of the monic E relation are
checked separately; the leading coefficient is the already paid inverse.
Every transport from the original literal trace to the six inputs, and
from their checked product to the original tableau endpoint, is proved.
The fixed resultant
lifts nonvanishing in characteristic zero; no actual tableau coefficient
is reduced modulo 17.

This is not an unrestricted ten-stage exclusion. Unequal openings,
some clean defects, and shorter active chains are outside this theorem.
The [general sharp real lower bound of eleven](../sdirk-eight-width-ten-no-positive-diagonal-valuation-at-786433/README.md)
is separately established in the written proof and exact certificates.
This packet closes one original branch in Lean; it is not a native formalization
of that full stage-count theorem.

## Reproduction

Run replay.py with --regenerate to check exact regeneration and
independently rebuild the pinned proof closure, including the fresh
26-declaration axiom audit, from verified ancestor objects. The source
input must contain the previously verified opening-axis and other chart
packets. All worker checks used Lean 4.36.0 with serial 30-second / 3 GiB
per-source limits. There are no evaluator or unchecked arithmetic axioms.
