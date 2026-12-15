# Strict SDIRK of exact order nine in 13 stages

This real-algebraic tableau attains the [13-stage lower bound](../../lean/RKCert/SDIRKStageFloor.lean). Its common diagonal is approximately 0.338265863443080213. All 486 rooted-tree order conditions through order nine vanish exactly, and the order-ten chain condition fails. This gives the exact minimum over the reals. The lower bound is formalized in Lean; the upper bound here is checked by exact number-field arithmetic and rational real-root isolation.

## Tableau and verification

The [exact archive](tableau.json.gz) is the definition of the tableau. The [ordinary 13-row tableau](real-tableau.csv) shows its coefficients rounded to 18 decimal places; the rounded entries are not themselves an exact order-nine tableau.

Choose the isolated roots $q\in(0.13660,0.13662)$ and $z\in(1.29427,1.29430)$ of the degree-eight and cubic polynomials stored in the archive. Polynomial signs at the endpoints and a derivative of fixed sign prove existence and uniqueness in each interval. The exact calculations take place over $\mathbb Q(q,z)$, which has degree 24. The two defining polynomials are irreducible of coprime degrees.

The archive gives eight successive blocks of dimensions $1,2,2,1,2,2,2,1$. A single-stage block uses scalar coordinates. A pair is represented by functions linear in a coordinate $h$, with multiplication reduced modulo the stored monic quadratic $h^2-S h+P$. The coefficient basis in each pair is $(1,h)$. Rational interval calculations in the selected real embedding prove that all five quadratics have two distinct real roots. Evaluating at those roots identifies the algebra with two real stage coordinates and makes multiplication entrywise. For the physical ordering, use the smaller root first within each pair.

The archive's matrix $N$ acts in these coefficient coordinates. Its block diagonal and all blocks above it are exactly zero. Consequently $A=\gamma(I+N)$, with $\gamma=(7q+2)^{-1}$, has precisely this nonzero common diagonal in ordinary stage coordinates. For each block the stored weight represents a scalar or a linear function of $h$. The output is the sum of the products of these weights and stage values at the individual roots. Equivalently, apply the trace of the block algebra to the product of the stored weight and the stage vector. This equivalence avoids adjoining the five square roots when checking the elementary weights.

The verification starts from the leaf and recursively applies this actual $A$ to the child weight vectors and takes their entrywise product in each block. It computes the tree factorial independently from the same root decomposition. No simplifying order assumptions are used by the archive readback.

## Reproduce

Use Python with `python-flint` and SymPy. Run:

- `python3 -Bu real.py` to certify the root intervals, the nonzero diagonal, and the five positive discriminants.
- `python3 -Bu readback.py` to verify all 486 conditions directly from the archived coefficients.
- `python3 -Bu chain10.py` to check the exact order-ten chain failure.
- `python3 -Bu produce.py` to reconstruct the exact archive from the source equations.
- `python3 -Bu table.py` to verify the rounded ordinary 13-row CSV from rational enclosures.

The SHA-256 of the uncompressed exact archive is `824794a915237949399e5a13d270235c8a8bb07c18bb674e612da890115dda40`.

## Why three clean receivers cannot finish order ten

Retaining this seed's thirteen clocks and the three actual columns
$Ac,Ac^2,Ac^3$ on those coordinates, an order-ten extension with at most
three added stages needs a nonzero-output added stage that fails C(4).
Old output weights are free. Even old taps may change if those particular
columns stay fixed. Individually silent new rows may be dirty. This is a
construction obstruction, not a sixteen-stage lower bound.

Use the seed's scale $\gamma$, $T=A/\gamma$ and $x=c/\gamma$. Put
$D_j=jTx^{j-1}-x^j$ for $j=2,3,4$, with coordinatewise powers.
Every product of $x$ and these defects of grade at most nine is
output-null if it contains a defect. Expanding a $D_j$ replaces an
attached size-$j$ bush by $j$ attached leaves, with the normalization
making their scalar contributions equal. All terms are paid at the
same ordinary rooted order (one plus the grade).

Assume now that every nonzero-output added row is C(4)-clean. The old
output covector annihilates
$$
 D_2,\qquad x^i D_3\ (0\le i\le2),\qquad
 x^i D_4\ (0\le i\le5),\qquad D_4^2.
$$
These eleven columns are independent by the replay below. Write the old
covector $aU+bV$ in a basis of their annihilator. Homogenize the remaining
scalar moments by a target scale $m$:
$$
 R_j=m\gamma^{-j}/(j+1)-aU(x^j)-bV(x^j),\qquad 0\le j\le9.
$$
If $m=1$ is attained, the $5\times6$ Hankel matrix
$(R_{i+j})_{0\le i<5,\ 0\le j<6}$ factors through the at most three new
row evaluations, even with repeated clocks and signed weights. Its
$4\times4$ minors are ternary quartics in $m,a,b$. The replay shows that
they span all fifteen quartics. Their simultaneous vanishing therefore
implies $m^4=0$, excluding $m=1$.

Run `python3 -B frozen_receiver.py tableau.json.gz`. The checker reads the
[original archive](tableau.json.gz) and uses its actual
[block algebra](base.py) and [matrix convention](construct.py): the
archived coordinate is $h=x-1=N\mathbf1$ and each pair satisfies
$h^2-Sh+P=0$. The real splitting verified above identifies its coefficient
coordinates with the real physical stages. Both ranks are computed at
$p=193,\ q=143,\ z=172$, a good reduction of the same two fixed defining
root relations. All archive
denominators and chosen pivots reduce to units. The first selection
therefore gives a characteristic-zero annihilator basis with the
computed reduction. The second rank gives a nonzero quartic coefficient
determinant over the same field, hence also over its real embedding.
No unknown clock or weight is reduced modulo $193$.
