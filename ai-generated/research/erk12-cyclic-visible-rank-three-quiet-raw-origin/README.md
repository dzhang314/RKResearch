# The quiet raw origin is impossible at visible length three

**Scope.** Work over the reals with an original strictly explicit eighteen-stage tableau of ordinary rooted-tree order twelve and genuine pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic visible-stable case, measured head length three, and \(b_1=\ell_1=0\) at the original physical origin. There is no quartic-rank or fixed ordinary zero-count assumption. This is a written exclusion with exact rational replay.

By the [rank-independent length-three reduction](../erk12-cyclic-visible-rank-three-common-head/README.md), the genuine head fits a cubic polynomial \(R\) on the actual active coordinates, and the genuine dormant living clock hull \(D\) is cubic. They satisfy \(RD=\lambda L_6\) with \(\lambda\ne0\). At the first nonorigin dormant living site, of clock \(x\), the actual grade-six primitive identity implies

$$
 \int_0^x X R(X)\,dX=0.
 \tag{1}
$$

The reduction proves that such a site exists, that it is an original physical site, and that the earlier original origin contributes zero to this mark. No numerical ordering of the physical clocks is imposed.

The [real Legendre root theorem](../erk12-eighteen-native-gauss-real-root-boxes/ERK12WidthEighteenGaussRealRootBoxes.lean) supplies six distinct roots in \((0,1)\), one per exact rational interval. Since \(D(x)=0\), \(x\) is one of those roots. After dividing by its nonzero leading coefficient, \(R\) is the monic hull of three of the six roots. Thus (1) is one of the following exact evaluations, where \(\{a_1,a_2,a_3\}\) is a selected triple of roots:

$$
 \int_0^x X\prod_{j=1}^3(X-a_j)\,dX
 = x^2\sum_{k=0}^3\frac{x^k}{k+2}[X^k]\prod_{j=1}^3(X-a_j).
 \tag{2}
$$

The [exact rational replay](check.py) independently checks the sign-changing endpoint brackets for \(L_6\) and encloses all \(20\cdot6=120\) evaluations (2). In particular the 60 cases with target outside the chosen hull include every actual dormant target; the additional 60 cases with target in the hull also exclude zero. The enclosure does not treat repeated occurrences of a root as a new mathematical variable: bounding its possible values independently at each use still encloses the actual common value. In every case the certified absolute value is greater than \(10^{-7}\). Multiplication by the nonzero leading coefficient of \(R\) cannot turn it into zero. This contradicts (1).

The result treats only the quiet raw origin at length three. It does not exclude other head lengths, the wholly raw sextic alternative, or all width-eighteen tableaux.
