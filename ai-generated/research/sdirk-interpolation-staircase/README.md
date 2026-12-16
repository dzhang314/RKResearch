# An exact-order SDIRK interpolation staircase over rings

**Theorem.** Let $p\ge1$, let $R$ be a nonzero commutative unital ring in
which $p!$ is a unit, and let $\gamma\in R$ be nonzero. There is a strict
SDIRK tableau with common diagonal $\gamma$, ordinary rooted-tree order
exactly $p$, and $p(p+1)/2+1$ stages. The construction does not require
unit output weights or an ordering on the coefficient ring. The same
construction with $\gamma=0$ is explicit.

**Proof.** The goal is to construct a final layer of stages at which
every normalized Butcher weight vector of order $m\le p$ has the value
$c_i^{m-1}$. Then matching the first $p$ scalar moments proves all order
conditions, while deliberately missing the next moment certifies exact
order.

Use the [normalized recurrence](../newton-tail-order-raising/NEWTON-TAIL.md#1-normalization-and-available-readouts):
the one-vertex weight is $1$, extending a tree of size $m$ applies
$mA$, and a rooted sum multiplies the two entries. Start with one
stage of diagonal and abscissa $\gamma$; it already has the required
property through order one.

For each $2\le d\le p$, append a layer at abscissae $0,\ldots,d-1$,
using $0,\ldots,p$ instead in the final layer. The previous layer has
$d-1$ abscissae with unit pairwise differences (vacuously when it is
the initial stage). Let $\ell_j$ be its cardinal polynomials. At new
abscissa $x$, place $\gamma$ on the diagonal and put
$J_x(\ell_j)-\gamma\ell_j(x)$ on the earlier stage $j$, where $J_x$
is the polynomial integral from $0$ to $x$ on degrees at most $d-2$.
All other entries are zero. This uses only divisions by units: the
clock differences and the integration denominators divide $p!$.

For any child tree of size $m\le d-1$, the previous layer and the
already proved smaller tree at the new stage have the values of
$f(X)=X^{m-1}$. Interpolation makes the off-diagonal row action
$J_x(f)-\gamma f(x)$; the diagonal restores $\gamma f(x)$. Extension
therefore gives $mJ_x(f)=x^m$. The rooted-sum rule handles all children
of the root. This proves the desired values through order $d$ by
induction on tree size. The constant case also shows that the new
row sum is $x$.

Place all output weights on the final $p+1$ nodes. The Vandermonde
matrix is invertible because its differences are units. Prescribe
moments $1/(k+1)$ for $k<p$ and $0$ for $k=p$. The first moments give
the order conditions through $p$. The cleared next bush then has
left-hand side $0$, not $1$, whether or not $p+1$ is a unit. Counting
the initial stage and the appended layers gives $p(p+1)/2+1$.
For $p=1$, append a row of diagonal $\gamma$ and strict tap
$-\gamma$, and put weight one on that row. Its abscissa is zero,
so the same next-bush argument applies. ∎

The result is a uniform fallback, not a replacement for the sharper
leading coefficient $1/8$ where that construction applies. In
particular it covers small prime fields and rings not covered by the
field-size hypotheses of that construction. With $\gamma=1$ the
construction also works over $\mathbb Z[1/p!]$, and base change
preserves the cleared failure of the next bush.

For diagonal $1$, the separate [written selective-pins construction](../rational-sdirk-two-order/selective-pins/README.md)
reduces the bound to $3p^2/8+O(p)$ over paid rings and $p^2/4+O(p)$
over paid fields or semilocal rings. These bounds have exact replays,
not the Lean verification below; the construction does not support a
prescribed nonunit diagonal.

**Verification.** The [Lean construction](../../lean/RKCert/ReviewedNative/SDIRKInterpolationLayer.lean)
proves `exists_exactOrder` over every nontrivial commutative ring with
`p!` a unit. It constructs the cardinal coefficient tables, the
literal chronological layers, and the output weights, and proves both
the exact stage count and failure of the next order. The
[Lean audit](../../lean/AuditSDIRKInterpolationStaircase.lean) also
instantiates the theorem over `ZMod 25` with nonunit diagonal $5$
and over `ZMod 2` at order one.

`python3 replay.py` independently evaluates ordinary, unnormalized
Butcher weight vectors in 184 exact modular tableaux through order
nine, including nonunit nonzero diagonals in composite rings. It
checks 11,392 cleared order conditions and fails the next bush in
every tableau.
