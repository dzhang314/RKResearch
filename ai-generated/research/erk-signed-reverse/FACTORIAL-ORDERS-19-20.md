# Explicit methods of orders 19 and 20 over local rings

Over every nonzero commutative local ring in which the corresponding
factorial is a unit, **63 stages** suffice at order 19 and **69 stages**
at order 20. This includes all admissible fields. The same bounds hold over finite-characteristic rings
with the same factorial condition. The unrestricted uniform bounds
remain [64](order-19-factorial-64/README.md) and [70](order-20-factorial-70/README.md).
The smaller real upper bounds are unchanged.

The [same projection](projected_middle.py) now reconstructs two
omitted reverse polynomial coefficients and eight higher coefficients
from ten live quadrature samples. Both orders use the same 27 forward
rows, 19 scalar quadrature sites and two endpoint identifications.

- At order 19 remove a reverse row, retaining 19. The two scalar
  grids are asymmetric. Interpolation integrates through degree 18.
- At order 20 retain 25 reverse rows but remove one scalar site.
  Symmetric grids give degree 19 by oddness of the remaining monomial.

## Replay and coefficient domains

~~~sh
python -B verify_projected_pair.py --order 19
python -B verify_projected_pair.py --order 20
~~~

To print any of the four tableaux use
`python -B projected_middle.py 19 --grid 1`, changing the order to
20 or the grid to 2 as needed. The [replay](verify_projected_pair.py)
pins each digest and denominator, applies [exact graded spans](AUGMENTED-SPANS.md)
to the literal coefficients, and checks two next-order trees:
the bush and the tree with one child a bush of order 12 and every
other child a leaf. For each tableau the two normalized defects
have coprime numerators. This proves exact order after base change.

The denominator gcds are
\(46107710399190856669349031936000000000\) at order 19 and
\(825697703526413387648090112000000000\) at order 20.
Both divide the fourth power of the respective factorial. In any
admissible local ring one of the two denominators must therefore
be a unit. In finite characteristic, choose a denominator prime
to each prime-power factor of the characteristic and combine the
tableaux entrywise by the Chinese remainder theorem. This does not
prove the shorter bounds over arbitrary nonlocal rings. The checks
are exact arithmetic, not Lean certificates.
