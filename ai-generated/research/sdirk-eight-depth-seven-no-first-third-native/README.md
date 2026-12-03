# Two first-height clocks force a common third-height clock

In a lower triangular tableau of ordinary order eight over a characteristic-zero field with at most ten stages and a common nonzero diagonal g, consider the original vertices that can reach an individually nonzero output weight. Label each by its longest **incoming** strict-edge path. Suppose height zero has a single source, height one has exactly two vertices of distinct clocks, and height two is a singleton k. Then every active height-three vertex i satisfies
`2(cᵢ−g)=3(cₖ−g)`. The total depth need not be seven for this statement.

Consequently, if there is no eight-edge path to a live weight, the [previous first-height split](../sdirk-eight-depth-seven-first-split-native/README.md) now leaves exactly four possible pairs of doubled heights: **{1,2}, {1,4}, {1,5}, {1,6}**. This is a necessary condition. It does not assert that any of the four layouts exists, or eliminate them.

## Why the third-height mean is forced

1. The nonsingular rank recurrence gives dim E₂ = 4, dim E₄ = 8, and F₄ = R E₂ with dim F₄ = 4. Here E contains the real tableau's actual tree columns (over the stated field), F is its pure-defect space, and R = CA − AC − A² with C = diag(c). To read a fourth defect, it therefore suffices to find four coordinate pivots.
2. Put N = A − gI, h = N1 = c − g1, and denote the two nonzero, distinct first-height shifts by u,v. If the middle stage takes coefficients a,b from these two rows, at least one is nonzero by its actual arriving path. Write Y = au+bv, Z = au²+bv². The original physical cubic gives 2Z = hₖY. Vanishing Y would force both coefficients to vanish by the two-by-two Vandermonde calculation. Thus Y is nonzero, even when hₖ is zero.
3. The columns 1, h, h⊙(h−u1), Nh lie in E₂ and have four triangular nonzero evaluations at the source, the two first-height rows, and k. These rows form a closed prefix for the actual edge map, even if not consecutive in execution order. R preserves the pivots with multiplier −g². The column [A,R]h belongs to F₄ and vanishes at those four rows: its strict form is 2N diag(h) Nh − N² diag(h) h − diag(h) N²h. The pivots force it to vanish everywhere.
4. At height three, a nonzero actual tap t from the single middle row is necessary. The quartic column there is t((2hₖ−hᵢ)Y−Z). The first cubic reduces this to the claimed mean, cancelling tY only. Skipped edges and arbitrary output weights are retained; the proof does not use the weight of any of these vertices.

## Replay

In this packet in a merged checkout:
```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B replay.py plan | diff -u closure.txt -
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The last command rebuilds all project sources from an empty directory, including the independent public consumer. Only the exact known ancestor GradedProducts diagnostic is allowed; new modules are warning-free. The separate rational replay uses literal five-row A, its row sums, R and [A,R] rather than assuming the strict formula. Its stencils are controls, not candidate order-eight tableaux.
