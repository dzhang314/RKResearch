# Thirteen individually marked rows cannot complete the fixed nine-row inlet

For the [fixed first nine rows](../dirk14-eleven-active-rough-weight-physical-order-eleven/README.md), no real lower-triangular order-fourteen completion in twenty stages has exactly **thirteen individual nonzero entries** $b_i f_i$, where
$$
 \mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,\qquad
 \mathbf f\coloneqq A\mathbf h .
 \tag{1}
$$
There is no assumption about distinct abscissae, signs, or nonzero pooled weights. Every later row and every output weight is free. This does not rule out twenty stages with other support counts or a different inlet.

For clarity, R always means the thirteen *physical indices* with $b_i f_i\ne0$. At a given clock $x$, the *pooled marked weight* is $\sum_{i\in R:c_i=x}b_i f_i$, which can vanish. A separate quantity is the *ordinary scalar weight* $\sum_{i:c_i=x}b_i$. One pool can vanish without the other. Set d equal to the number of occupied clock values in R, whether or not their marked pools vanish.

The only old rows with nonzero f are $T=\{3,5,7,8,9\}$ at five different abscissae, and rows 2,4 at one common abscissa u distinct from all of T. On T, h is zero; at 2,4 both f and h distinguish the two entries. Rows 1 and 6 have zero f and h at $0,s$; row 5 also has clock s. Let r count the members of T in R, and a count the members of $\{2,4\}$ in R. Every omitted old row with nonzero f has zero output weight. The number of new rows outside R is $r+a-2$.

There are three logical outcomes, not a single generic-rank assumption.

* Thirteen distinct sites force a rational stage trace. The two non-quartic possibilities supply twelve independent low-order traces, leaving too little space for the actual unmarked coordinates. This argument is below; its finite quadrature tests are [given separately](short-quadratures.md).
* For twelve or eleven distinct sites, averaged weight vectors need not be the physical vectors at repeated sites. Variance, cubic, and mixed original moments either remove a canceled pair **from the relevant weighted sums only**, or make a genuine triple contribute the extra independent vector needed for a dimension contradiction. See [the collision proof](collisions.md).
* For ten or fewer sites, all marked pools must vanish. This is a signed scalar quadrature problem, not an argument that all physical marks disappear. The [same collision proof](collisions.md) resolves these cases by scalar support, including three productive triples.

## Thirteen distinct sites

The [general two-discrepancy lemma](../dirk14-fixed-nine-twelve-physical-marked-all-collisions/README.md) shows h vanishes on R. In particular old rows 2 and 4 have zero weight, $a=0$, and $2\le r\le5$. The remaining possible contributors to ordinary quadrature outside R are old 0 and s and $r-2$ new rows; call these r physical positions M. The other $5-r$ old T-rows, not in R, have zero output weight.

Let G be the monic hull of the thirteen marked abscissae. The physical marked weights have the form $L(c_i)/G'(c_i)$ with $\deg L\le2$ and $L\ne0$ at each marked site: they annihilate scalar powers 0 through 9. For a size-n tree with $n\le10$, its actual vector multiplied entrywise by L on R has a polynomial representative of degree at most $n+1$, by the marked Vandermonde moments. Let F and H represent $Lf$ and $Lf^2$, of degrees at most six and ten since $f^2$ has tree size nine. At thirteen points $F^2=LH$; both sides have degree at most twelve, so this holds identically.

An ordinary quartic trace for f would give quadrature of $pP_9$ on at most r nodes including old 0 and s, impossible even with one more position by the [short-quadrature cases for twelve marks](../dirk14-fixed-nine-twelve-physical-marked-all-collisions/README.md). There are just two alternatives. If L is constant, $F^2=LH$ gives f a polynomial trace of degree exactly five. Any squarefree L of degree one or two divides F and gives an ordinary quartic by the square identity. If L has a double root z, a non-quartic trace is $f=U/(x-z)$ with $U(z)\ne0$, $\deg U\le5$. In both surviving cases,
$$
 \sigma(c_i) f_i=U(c_i)\quad(i\in R),\qquad
 \sigma=1\ \text{or}\ \sigma=x-z,\qquad \deg U\le5 .
 \tag{2}
$$
In the polynomial case U has degree exactly five; in the other case $\sigma$ is nonzero at every marked site. Since $\deg(\sigma q)\le9$ for $\deg q\le8$, ordinary order and the marked moments give
$$
 \int_0^1 U(x)q(x)\,dx=\sum_{i\in M} b_i U(c_i)q(c_i),
 \qquad \deg q\le8 .
 \tag{3}
$$
The [finite quadrature proof](short-quadratures.md) rules out $r=2,3$. At $r=4,5$ it proves all r sites of M distinct with nonzero U-values, all new M-sites effective, and $U(c_i)\ne\sigma(c_i)f_i$ at any omitted old T-row.

The [native rank theorem](../dirk-marked-krylov-strict-codimension-native/README.md) allows dimension at most eighteen for the genuine stage space through size ten. We now exhibit nineteen dimensions. First, on R there are twelve independent traces. In the quintic case use the scalar powers of degrees zero through nine, then $x^5 f$ (degree ten) and $x f^2$ (degree eleven); their tree sizes are all at most ten. In the pole case use those ten powers and $f,f^2$. Any linear relation, after multiplication by $\sigma^2$, is a polynomial of degree at most eleven vanishing at thirteen sites. Evaluation at z, then division by $\sigma$ and evaluation at z again, kills both coefficients of the pole terms. Independence follows.

Next, h and its entrywise square span the two independent coordinates of old rows 2 and 4. Indeed h vanishes on R, at both old M-anchors, and at the omitted old T-row when there is one. At the new M-rows it vanishes by its ordinary marked moments: these isolate the distinct weighted entries and their weights are nonzero. Thus the two old values of h are opposite and nonzero and all other coordinates vanish.

Finally form the size-at-most-six vector
$$
 \boldsymbol{\Delta}\coloneqq \sigma(\mathbf c)\odot\mathbf f-U(\mathbf c).
 \tag{4}
$$
It vanishes on R. Correct the old pair coordinates by h and its square. Its remaining support consists of exactly five physical positions: all r members of M, and the $5-r$ omitted old T-positions. If their clocks are distinct, its multiples by the powers of the clock through degree four are independent. Otherwise $r=4$ and the single omitted old T-position shares a clock with a member of M. There are four distinct clock multiples, and the product $\mathbf f\odot\boldsymbol{\Delta}$ is a fifth independent direction (size at most ten). After division by the nonzero entries of $\boldsymbol{\Delta}$, clock polynomials agree on that pair whereas f is zero on M and nonzero at the omitted T-position. Correct the two old pair entries after each operation. These five dimensions plus the previous twelve and two contradict eighteen. This completes the distinct-site case.

## Replay

With python-flint and SymPy, run in this directory:

    python3 -B replay.py | cmp - expected.txt

Set RK_RESEARCH_DIR to the containing research directory if the pinned packets are not adjacent. The replay checks 360 new sextic-amplitude minors, two projective incidence certificates, and all 95 scalar Hankel tests. The two earlier dispatchers supply the pinned quartic-support exclusions and the generic h-vanishing lemma. This is a proof with outward arithmetic for its new finite inputs, not a new native Lean tableau endpoint.
