# At width at most ten, the order-eight SDIRK stability pole records the actual active depth

Let A be lower triangular over a characteristic-zero field, with one common nonzero diagonal g, at most ten stages and ordinary order at least eight. Let d be the maximum number of strict, individually nonzero dependencies in a path ending at a stage with an individually nonzero output weight. Then d is 8 or 9 and
```
bᵀ(A−gI)^d 1 ≠ 0.
```
Consequently the scalar stability function has a pole of exact order d+1 at 1/g: its reduced denominator, normalized to constant term one, is (1−gz)⁹ at depth eight and (1−gz)¹⁰ at depth nine. This does not assert either kind of tableau exists or improve the real strict width interval 10–11. It makes no positivity, distinct-clock, or full-weight-support assumption.

**Depth accounting.** All ten stages are active by the characteristic-zero nonsingular floor (otherwise trim to at most nine). The [completed depth-seven exclusion](../sdirk-eight-depth-seven-source-only-impossible/README.md) together with the prior depth floor gives d≥8, and ten vertices give d≤9. If d=9, one nine-edge path uses every vertex. Its chronological order is forced, so there is only one such path. Its live terminal weight times the nine nonzero taps is the asserted scalar.

If d=8, there are nine nonempty forward levels and exactly one double. The [forward](../sdirk-eight-saturated-first-two-heights/README.md) and [signed reverse](../sdirk-eight-saturated-signed-reverse-heights/README.md) flags give a unique original source and sink; height 8 vertices are terminal, so neither endpoint can be double. A singleton first height forces singleton height 2, ruling out double 2 as well. The [3/5 exclusion](../sdirk-eight-depth-eight-double-three-five-impossible/README.md) leaves 1,4,6,7. These are actual forward heights, not a presumption about reverse complements.

* At double 4 the [central noncancellation theorem](../sdirk-eight-depth-eight-central-noncancellation/README.md) gives bᵀN⁸1≠0 outright for N=A−gI, with both actual end accelerators individually nonzero and the central two-edge sum nonzero.
* At double 1 there is a true double at first height in the ordinary direction. At forward double 6 or 7 there is a true double first height in the signed reverse direction by the [double-first conversion](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md). This uses the proved true-height result, not a formal replacement h↦8−h. Write M,z,r in this direction for N,1,bᵀ or Nᵀ,b,1ᵀ. In each case the [two-donor Vandermonde](../sdirk-eight-saturated-signed-reverse-heights/README.md) proves (M²z)₂≠0 at the true singleton of height 2. The six heights 3,…,8 are also singletons; each consecutive edge from the preceding singleton is live on a true eight-edge path. Since Mʲz vanishes below height j, its coordinate at j is exactly that live consecutive tap times the (j−1)-coordinate of M^(j−1)z. Thus (M⁸z)₈≠0. It is the only possibly nonzero coordinate. Its terminal multiplier is either the original live sink weight or 1 in the signed experiment. Hence rM⁸z=bᵀN⁸1≠0 even with silent interior original weights.

**Pole calculation.** For j>d every weighted j-edge path has a zero factor, so bᵀNʲ1=0, without claiming N^j=0 outside the active graph. The finite resolvent expansion gives
```
R(z) = 1 + Σ_{j=0}^d (bᵀNʲ1) z^(j+1)/(1−gz)^(j+1).
```
After multiplication by (1−gz)^(d+1), evaluation at z=1/g leaves precisely (bᵀN^d1)/g^(d+1), which is nonzero. This proves the exact pole order without treating any tree of grade eight or nine as an order condition.

`python3 -Bu dispatch.py` verifies all pinned source statements and tests the numerator evaluation by coefficientwise integer polynomial expansion with arbitrary formal top coefficient (each scalar basis term separately). The graph implication is the source argument above, not a claim of an end-to-end native HasOrder adapter.
