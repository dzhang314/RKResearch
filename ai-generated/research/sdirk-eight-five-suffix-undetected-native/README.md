# Five singleton suffix levels force the weighted quadratic defect to vanish

Let a lower triangular tableau over a characteristic-zero field have ordinary order at least eight, at most ten stages, and common nonzero diagonal g. In **any** increasing seven-edge height cover with a single original vertex at each of heights 3,4,5,6,7, every physical stage satisfies
```
bᵢ [2(Ac)ᵢ − cᵢ²] = 0.
```
Weights may be signed or zero, and a clock may repeat. In particular, the {1,2} alternative of the [three-pair necessity](../sdirk-eight-depth-seven-three-pairs-native/README.md) cannot occur when the weighted quadratic defect is nonzero, including full individual output support. This result **does not** exclude {1,2} with vanishing weighted defect, or {1,5}, {1,6}, or higher active depths.

## Why an ordinary square can be used at the signed end

Write Δ=2Ac−c², M=(A−gI)ᵀ, C=diag(c), and d′=2Aᵀ(I−C)b−(I−C)²b. We need to compare Δ to the actual signed d′. In any order-p method, a pure forward vector x of grade j gives a row (bᵢxᵢ) annihilating the grade-k ordinary tree space whenever j+k+1≤p. This follows by applying order to the actual rooted product of x with each test column. It needs no division. Thus both the weighted Δ and the signed d′ annihilate the grade-five space. Its annihilator has dimension at most one; d′ is nonzero at the unique sink since its entry there is g² times the nonzero sink weight. There is therefore a scalar α such that bᵢΔᵢ=αd′ᵢ at every original site.

Suppose α≠0, and set q=Δ/α. This divides by a single global scalar, **not** by individual output weights. Even at a silent stage the identity bᵢqᵢ=d′ᵢ is literal. The column q is an ordinary pure quadratic, so q² is an ordinary pure quartic.

Set V=(A−gI)³1, which vanishes below original height 3. In descending height order on the five singleton sites, write yᵢ=1−cᵢ and mᵢ=8! bᵢVᵢ. All other sites drop out. The following three families are paid by the original order-eight equations:

* Five moments of m against yᵏ, 0≤k≤4, agree with the pre-existing FivePrefix.M calibration. These are ordinary readings of k reflected clock factors after the three hops in V.
* The three moments of mq against yᵏ are zero for 0≤k≤2. This uses only d′ annihilating yᵏV, an ordinary grade-at-most-five column.
* The square reading ∑mᵢqᵢ² is zero because the **ordinary** q² is pure and V has grade three. The proof does not square a signed reverse row or assume a weight-normalized reverse tableau.

At the sink and its sole preceding neighbor the original b weights are already known to be nonzero. They give the two normalized q values g² and 2(gy+(y−g)g)−y² at the first two reflected slots. No live-weight or distinctness guard is imposed on the other three sites. The division-free five-site cardinal identity would now force its square polynomial to vanish. But the [reflected clock fit](../sdirk-eight-depth-seven-three-pairs-native/README.md) gives the exact degree-42 root and all five clock coordinates, and the [original-field certified nonzero square](../sdirk-eight-five-singleton-degree-forty-two-exclusion-native/README.md) forbids this. Thus α=0, as claimed.

## Replay

From this directory after merging the source paths:
```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B replay.py plan | diff -u closure.txt -
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The Lean replay uses the pinned 4.36.0 Mathlib and an empty directory for all project objects. All new modules are warning-free; only the exactly pinned old GradedProducts diagnostic is admitted. The independent Python controls integrate directly in ordinary monomials and solve the five-by-five and three-by-three systems at two proof-independent sample places. A further 512 five-site fixtures test the division-free identity with silent masses and coincident clocks. The two sample fibres and those fixtures are checks, not a characteristic-zero transfer: the native contradiction uses the original-field square certificate.
