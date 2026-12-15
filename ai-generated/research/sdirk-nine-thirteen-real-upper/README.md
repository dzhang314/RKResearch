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

## Keeping the old donor trace requires five new live clocks

An order-ten extension that keeps this seed's thirteen clocks and actual
columns $Ac,Ac^2,Ac^3$ needs at least **five distinct clocks among added
rows with nonzero output weight**, counted even when they also occur in
the old array. Old weights may change, old taps may change if the donor
trace stays fixed, and signed weights and individually silent rows are
allowed. This rules out the frozen route with at most four new rows.
It is not an unrestricted 18-stage lower bound.

### The old donor identity

Normalize by the seed's $\gamma$, so $T=A/\gamma$, $x=c/\gamma$, and
$D_j=jTx^{j-1}-x^j$ for $j=2,3,4$. In a putative order-ten tableau
$$
 b^\top(x^k D_j)=0 \qquad (j=2,3,4,\ 0\le k\le9-j).
$$
Indeed $jTx^{j-1}$ and $x^j$ replace one attached bush of size $j$ by
$j$ attached leaves with matching exact normalizations. The other $k$
leaf attachments give ordinary order $j+k+1$.

The exact replay verifies three facts on the old coordinates. The only
nonzero $D_2$ is at row 1. The $D_3$ support is contained in rows
$1,2,3,6$, with nonzero values at each of $2,3,6$; these four old clocks
are distinct. On the **other nine rows** it checks the common identity
$$
 (x-\eta)D_4=Q(x),\qquad Q=\alpha J_4+\beta J_5,\qquad \alpha\ne0 ,
$$
where $J_j$ is the shifted Legendre polynomial on the normalized scalar
interval, scaled as $J_j(X)=\gamma^{-j}P_j(2\gamma X-1)$ with standard
Legendre $P_j$. The scalar functional is
$\mathcal I(X^k)=\gamma^{-k}/(k+1)$. Hence $\mathcal I(X^kQ)=0$ for
$0\le k\le3$ and $\mathcal I(X^4Q)\ne0$:
$X^4$ has a nonzero $J_4$ coefficient and $J_5$ is orthogonal to it.

### Borrow matched old weights before counting the new clocks

Suppose the set $S$ of added nonzero-output clocks has size at most four.
The paid $D_2$ moments interpolate on $S$ together with the first old
clock. They force the first old weight to vanish unless its clock is
already in $S$. The weighted $D_3$ support is now contained in $S$
and at most three other labels (the old rows $2,3,6$). The seven
moments $0\le k\le6$ interpolate on this set. Thus all old
lower-defective rows outside $S$ have zero weight. This also handles a
new clock coinciding with any of the four exceptional old clocks:
the old and new weighted contributions there belong to the same pool.

On the full tableau set $E=(x-\eta)D_4-Q(x)$. The weighted vector $bE$
is supported only at clocks in $S$, since the nine other old rows have
zero $E$. For $0\le k\le4$, the marked fourth-defect moments give
$b^\top x^k(x-\eta)D_4=0$, and scalar quadrature gives
$b^\top x^kQ=\mathcal I(X^kQ)$ (degree at most nine). The first four
moments of the pooled $bE$ at $S$ therefore vanish, forcing all its
masses to be zero by the Vandermonde matrix. Its fourth moment is
$-\mathcal I(X^4Q)\ne0$, a contradiction.

The same proof permits changes to the thirteen designated old tuples
$(c,Ac,Ac^2,Ac^3)$. Mark the actual clocks of all live added rows and
of all live old rows with a changed tuple, not the pre-move clocks.
Outside these marks the argument still sees only the unchanged old
donor trace, so there must be at least five distinct marked clocks.
In particular, with three added rows at least two actual live
changed-old clocks must be distinct and outside the added live labels.

### Exact replay

The checker uses the original [`tableau.json.gz`](tableau.json.gz), with its declared real
embedding and real splitting above. It checks the original
$u=7q,z$ monic-field equations in rational arithmetic. Each pair's
coordinate is $h=x-1$ and $h^2-Sh+P=0$; the two physical $D_3$ values
in the first pair are nonzero because the checked defect is a nonzero
multiple of $h$ and $P\ne0$. For the common fourth identity, three
block-coefficient rows give a Cramer determinant and a nonzero
$J_4$ numerator. The checker verifies the resulting identity on all
nine block-coefficient coordinates without choosing a second real
root or doing any modular transfer.

Run `python3 -B frozen_receiver.py tableau.json.gz --full-trace`.
Omit the flag to replay the earlier clean-receiver Hankel certificate
with its original output.
