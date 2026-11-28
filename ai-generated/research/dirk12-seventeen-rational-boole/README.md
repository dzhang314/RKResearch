# Seventeen rational stages for exact order-twelve DIRK

The [literal rational tableau](tableau17.json) has **17 physical stages** and exact order twelve. It lowers the [previous rational upper bound of 18](../dirk12-eighteen-rational-three-copy/README.md), leaving the rational interval **15–17**. The upper bound for a single tableau over every nonzero commutative ring inverting 12! remains **18**. The real optimum remains **15**.

## The changed reverse fit

Use the same nine-row Boole old bank and three integrated copies at $1/3,1/2,2/3$ as the [uniform 18-stage construction](../dirk12-eighteen-factorial-boole/README.md). All 48 actual size-seven rooted profiles span its three-dimensional residual band. Remove the two original ordinary scalar clocks $1/18,7/6$ and put in the new clock $8/9$. In reverse order the eleven suffix rows are

$$
 1,\quad17/18,\quad8/9,\quad-1/6,\quad3/4,\quad5/6,\quad
 1/6,\quad1/4,\quad2/3,\quad1/2,\quad1/3 .
$$

The removed clocks and the released clock leave twelve distinct scalar sites including zero. The release occurs **second among the nonterminal reverse rows**, so the [one-release obstruction with a fixed first-three prefix](../dirk12-boole-twelve-scalar-one-release/TOP-LINE.md) does not apply.

The [new rational reverse block](reverse-fit17.json) passes the literal low rows and both degree-six top pairings on the full residual band. The first three forward suffix rows agree with the three integrated old copies up to differences of their matching coordinates. Redirecting those rows and their weights gives $9+11-3=17$ physical rows. The result is lower triangular, with diagonal entries including $0$ and $1/24$.

## Exact verification and coefficient-ring scope

Two separate integer enumerations check all **7,813 rooted-tree equalities** through order twelve. The least common denominator of the matrix and weights is

$$
 D=5039374016687003004211200
   =2^{12}3^{14}5^2 7^3 11^2\cdot13\cdot17^2\cdot19\cdot23\cdot151 .
$$

Thus the same equalities hold in any commutative ring inverting $D$. The normalized order-thirteen bush and mixed defects are $-135139/15519651840$ and $90851/3103930368$. Their denominators divide $D^{13}$, and their numerators satisfy

$$
 40853(-135139)+60768(90851)=1 .
$$

They cannot both vanish in a nonzero ring inverting $D$, even if it has zero divisors. The extra denominator primes explain why this tableau does not supersede the uniform factorial-only construction.

## Reproduce

From this directory:

~~~sh
python3 -B splice17.py /tmp/tableau17-rebuilt.json
cmp tableau17.json /tmp/tableau17-rebuilt.json
python3 -B verify_roots.py tableau17.json
python3 -B verify_partitions.py tableau17.json
sha256sum -c sources.sha256
~~~

The [end-to-end Lean proof](NATIVE.md) checks the literal tableau on pinned Lean/Mathlib 4.36.0 over every nonzero commutative ring inverting its denominator, including every characteristic-zero field.

The [portable Lean arithmetic](../../lean/RKCert/ReviewedNative/DIRK12RationalBooleSeventeenArithmeticCore.lean) checks the denominator facts and Bézout identity on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1, including nonvanishing of the pair of integer numerators over an arbitrary nonzero commutative ring. The full rooted-order replay uses the pinned Mathlib toolchain.
