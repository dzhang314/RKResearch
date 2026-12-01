# The first normalized prefix has order seven in the ERK12 exact-eight case

Consider an order-12 explicit Runge–Kutta tableau of width 18 over a
characteristic-zero field. Assume exactly eight nonorigin stages have zero
output weight and that the pure grade-six vectors vanish on every stage
with nonzero output weight. Then all eight zero-weight stages precede
the first stage with a nonzero weight and abscissa, and its normalized
prefix is a strict width-nine method of order at least seven. The pure
cubic rank is two in both the prefix and the original tableau.

The proof uses the exact [two-plane](../erk12-eighteen-raw-first-eight-two-plane/README.md)
and [three-plane](../erk12-eighteen-raw-first-seven-three-plane/README.md)
calculations to show that the first receiver integrates every true
grade-six input exactly. It then uses grade-seven rooted copy transport
and the uniform ERK stage floor. See the [written proof](PROOF.md) and
the native inputs pinned in `CHAIN.tsv`. The upgrade is not yet one
Lean theorem and does not exclude the whole width-eighteen case.
