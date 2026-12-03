# The signed singleton suffix leaves three doubled-height pairs

For a lower triangular tableau of ordinary order at least eight over a characteristic-zero field, with at most ten stages and common nonzero diagonal g, suppose no increasing eight-edge path of nonzero strict taps ends at an individually nonzero output weight. Then the two doubled true incoming heights are **{1,2}, {1,5}, or {1,6}**. Each carries two distinct physical clocks. In the first layout the original g is a root of the previously certified degree-42 polynomial and four of the late clocks are determined by g. These are necessary conditions, not assertions that any layout exists.

The [previous quartic restriction](../sdirk-eight-depth-seven-no-first-third-native/README.md) had also allowed {1,4}. The new contradiction needs only an increasing seven-level cover in which original heights 2,3,5,6,7 are singletons; it imposes no hypothesis at original height one. The degree-42 test instead needs original singleton heights 3,4,5,6,7. In neither case need the reflected level labels be the true reverse heights of individual vertices.

## The actual signed first step

Write N=A−gI, M=Nᵀ, C=diag(c), and H=I−gI−C. At the three singleton heights 7,6,5 write z,u,k for the actual vertices. The once-marked signed identity is M b=H b. The order and width conditions guarantee a seven-edge path through these singletons, so q=N(u,k)≠0. The top two signed reads give c(z)=1−g, t=1−g−c(u)≠0, b(u)≠0, and 1−g−c(k)=2t. This uses the feed into k, not b(k), which may vanish. The strict sink-to-k skip and arbitrary earlier taps are retained.

Put v=q b(u), B=g²+2gt−t² and E=4tg²−B(2g−t). On the k row of the genuine quadratic defect d′=2Aᵀ(I−C)b−(I−C)²b, the paid signed equation g²Hd′=BMd′ and the once-marked balance give
```
vE = 2g²t(3t−2g)b(k).
```
There is no division by 3t−2g or any later carrier weight. Independently, the k row is the sole overlap of the degree-five forward column and two restricted backward rows. Thus with L₀=bᵀN⁷1 and m=bᵀN(C−c(u)I)N⁵1,
```
v(−m) = 2t b(k)L₀.
```
Eliminating the original b(k) and cancelling only the earned v≠0 gives g²(3t−2g)(−m)=EL₀. The ordinary word models turn this into exactly the previously certified first-feed cubic at the reflected clock 1−c(u), not a cubic at a fictitious normalized reverse stage.

## Why the same arithmetic gates apply

For the scalar Volterra word model, reverse the order of all shifted integrations and centered multiplications, and replace each clock x by 1−x. The read changes by (−1) to the power of the number of centered multiplications. This holds for any finite word and any mark or shift parameters. The proof pairs the two polynomial arguments with the beta moments i!j!/(i+j+1)!. Integration moves across the pairing without a sign; a centered multiplication moves with a minus and a reflected center. No tableau, output weight, or analytic integration hypothesis is used in this scalar lemma.

Apply that identity to all five covariance equations on the original four singleton slots. Slots 2,3,5,6 produce the reflected arithmetic slots 1,2,4,5; slots 3,4,5,6 produce 1,2,3,4. The fixed-cover seven-step bound and the tall-root native theorem give a nonzero tall polynomial L(g). The first-feed cubic together with the first reflected system contradicts the pinned 1,2,4,5 gate. In the second system the pinned 1,2,3,4 gate forces d42(g)=0. Three reflected clocks, 1−c at original heights 6,4,3, are the respective clock polynomials 1,3,4 evaluated at g and divided by the explicit nonzero integer carrierScale; height 5 follows from the affine shift 2t. The original sink at height 7 has clock 1−g. In particular no denominator involving an individual weight was introduced and no nonlinear signed square is transferred.

## Replay

From this directory in a merged checkout:
```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B replay.py plan | diff -u closure.txt -
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The cold native checker starts with an empty project-object directory, builds the exact transitive closure serially with 30 seconds per file, and then builds a separate public consumer. Only the explicitly pinned pre-existing GradedProducts warning is admitted; all new sources are warning-free. The independent rational control iterates 6,560 literal scalar polynomial words and 192 original eight-row stencils, including a zero carrier weight, zero or nonzero skip, and vanishing calibration slope. Stencils check the exact physical identities before assuming order; they are not candidate tableaux.
