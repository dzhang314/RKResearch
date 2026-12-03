# Exact order twelve with twenty explicit stages in characteristic 41 and over the 41-adics

The two literal tableaux in this packet have exact order twelve
over `F_41` and `Z/1681Z`, respectively. Both satisfy all 7,813
denominator-cleared rooted conditions and are strictly lower
triangular. The cleared size-thirteen chain defects are 11 and 52,
respectively, and both are units. The second tableau reduces to
the first.

These are specializations of the
[published algebraic construction](https://github.com/dzhang314/RKResearch/blob/029897f037ee8546b68f8d9ab3d92a0a3a260ec6/ai-generated/research/erk12-f9-offmesh-interleaved-repeat-twelve/README.md).
In the coordinate order tau, s, x, z1, v, w the first root is
`(7,17,11,5,18,16)` and the first Hensel lift is
`(1401,345,1159,1604,1453,918)`. The fixed rational parameters
t and r reduce to `(31,15)` modulo 41.

The six rational gate functions are regular on this residue
class. Evaluating at the root representative and at its shifts
by 41 times the coordinate vectors modulo 1681 recovers their
Jacobian over the residue field. Its determinant is 18 modulo 41.
Multivariate Hensel lifting therefore gives a unique root of the
six equations in the residue class over the 41-adic integers.
The reconstruction uses only denominators certified nonzero
modulo 41: the scalar/decoder pivots, the ordinary nonzero
weights on the reverse support, the top correction pivots, and
the normalization factors of the four literal folds. All nonzero
checks used to select the topology are retained units. The algebraic
sufficiency proof in sections 2–4 of the published construction uses
polynomial primitive identities, degree-bounded exact quadrature,
causal linear elimination and literal row equality, not a real
ordering. Formal primitives require only the small denominators
paid through order twelve. Thus it applies at the Hensel root and
to all its reductions. The same chain defect is a unit, so the
upper bound is 20 for exact order twelve over the 41-adic integers
and rationals, and modulo every positive power of 41. The prime
field tableau also works over any field extension of `F_41`.

No minimality in characteristic 41 or end-to-end Lean theorem is
claimed. The two finite literal checks do not require the Hensel
argument or the algebraic sufficiency proof.

## Replay

    sha256sum -c SHA256SUMS
    node reconstruct.js > reconstructed.jsonl
    python3 -B verify.py reconstructed.jsonl | diff -u expected.txt -
    node hensel.js | diff -u hensel-exact.txt -

The Python checker enumerates rooted tree shapes independently
of the JavaScript reconstruction. The integer modular check and
the Hensel step use neither floating-point root isolation nor
interval residuals.
