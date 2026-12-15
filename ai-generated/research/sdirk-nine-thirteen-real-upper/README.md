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

## The fixed five-mark trace cannot be completed by interleaving

There is a different scaled low trace, changing old rows 12 and 13
and adding a replica, a pole row, and a moving row, which also
cannot have order ten in **any chronology preserving the old row
order**. Only the tuples $(c,Ac,Ac^2,Ac^3)$ are fixed; output weights
and other taps are free. Neither this example nor the preceding
obstruction is an unrestricted sixteen-stage lower bound.

**The prescribed data.** Use $\eta,Q$ from the old graph and
$r=x_7,\ s=x_{12},\ t=x_{13}$. The new normalized clocks are
$r,\eta,\kappa$, with the root $\kappa$ in
$(32268153143/8388608000,\ 1032580900577/268435456000)$ as specified
below. Every new row is C(3)-clean. Keep all old low columns except
the fourth defect at $s,t$. Let $O=\{4,5,7,8,9,10,11,12,13\}$,
$G=\prod_{i\in O}(X-x_i)$, $V=(X-r)(X-s)(X-t)$,
$H=V(X)(X-\eta)(X-\kappa)$, $C_0=-\mathcal I(X^4Q)$,
$L=\mathcal I(G)$ and $K=C_0G(\eta)/(Q(\eta)V(\eta))$.
Use the following masses to *define the donor defects*, not to
constrain the weights of any putative order-ten realization:
$$
 w_\eta=\frac{K}{G(\eta)(\kappa-\eta)},\qquad
 w_\kappa=\frac{L-K/(\kappa-\eta)}{G(\kappa)},\qquad
 B_i=b_i^{\rm old}-\frac{L+K/(\eta-x_i)}{(\kappa-x_i)G'(x_i)} .
$$
Let $d(z)=Q(z)/(z-\eta)$ and $e_z=C_0/[H'(z)(z-\eta)]$.
On changed old $s,t$ and new $\kappa$, set
$\delta_z=D_4(z)=d(z)+e_z/W_z$ with
$W_s=B_{12},W_t=B_{13},W_\kappa=w_\kappa$.
Use $w_\eta$ to choose $\delta_\eta$ so that the total weighted
$D_4$ moment vanishes, the old-clock masses being $B_i$ and the
replica's added defect mass being $e_r$. For $j=0,1$, let $U_j$
be the square-defect moment assigning the aggregate
$r^j(B_7d(r)^2+2d(r)e_r)$ at the replicated clock (all other sites
use their prescribed masses and defects). Choose the least root of
$U_1-rU_0=0$ in the displayed interval, and set the replica's
defect to $d(r)+e_r/v$, $v=-e_r^2/U_0$. The replay proves opposite
endpoint signs and all divisions valid on the interval.

**The causal cut.** A new C(2)-clean row cannot be first in a
nonzero-diagonal strict SDIRK tableau, since at the first row
$Ac=c^2\ne c^2/2$. So the seed's first old row fixes the common
diagonal $\gamma$. If a grade-six rooted combination $U$, with
scalar model $p$, vanishes on the first thirteen rows, let $P$ be
the product of the clock factors at rows 15 and 16. Then
$P(x)(T-I)U=0$ by lower triangularity and diagonal one, and order
ten requires $\mathcal I(P(J-I)p)=0$, $Jf(X)=\int_0^X f(Y)\,dY$.

To build $U$, let $m$ be the number of new rows in the first
thirteen. For $m\le2$ let $F$ be the hull of the seven unchanged
old supported clocks. Seek
$p=(F-qQ)/(X-\eta)$ and $U=p(x)+q(x)D_4$ up to a pure correction.
Set $q(\eta)=F(\eta)/Q(\eta)$, and for each of the two other
specified prefix rows (changed old or new) at $z\ne\eta$, set
$q(z)=-F(z)/E(z)$, $E=(x-\eta)D_4-Q(x)$ on that actual row.
Thus $q(r)=0$ if the replica is included. At the pole use the
Hermite condition
$q'(\eta)=[F'(\eta)+q(\eta)(\delta_\eta-Q'(\eta))]/Q(\eta)$ instead.
For $m=3$ omit old row 11 from the hull and multiply it by
$X+a$; determine the quadratic $q$ by the three new clocks, and
$a$ by the additional Hermite condition. Lastly use
$D_2,D_3,xD_3,x^2D_3$ to cancel the four inherited low exceptions
(the exact old support checks above apply). This preserves the
formal model $p$ and makes $U$ zero on the entire prefix.

The first thirteen contain the first $13-m$ old rows plus one of
eight subsets of new rows. Row 14 is the next old row or any
remaining new row, giving $3+9+6+1=19$ masks. The exact interval
replay excludes zero for every readout; the smallest certified
absolute separation is greater than $0.756$.

Run `python3 -B frozen_receiver.py tableau.json.gz --five-mark-causal`, also using the
existing [`real.py`](real.py) interval helper. It recomputes the prescribed
data from the unchanged archive and prints all nineteen bounds.
The zero-prefix proof uses only these low data, not any proposed
higher primitive repair.

## A replica-first extension forces the old terminal clock

Keep the archived thirteen clocks and $Ac,Ac^2$, changing $Ac^3$
only at two distinct supported old clocks $s,t$. Append a replica
at a third supported old clock $r$, then two distinct clocks $y,z$
off the nine supported old clocks and different from $\eta$. All
three new rows are C(3)-clean. This template cannot give order ten.
The common diagonal is fixed by the old first row. Output weights
and remaining taps are free; no unrestricted stage floor follows.

The literal archive satisfies signed D(1), in normalized coordinates
$(b^0)^\top(T-I)=(b^0)^\top\operatorname{diag}(a-x)$ with
$a=x_{13}=\gamma^{-1}-1$. Write $G$ for the old nine-clock hull,
$G_7=G/((X-s)(X-t))$, $V=(X-r)(X-s)(X-t)$, and
$H=V(X)(X-y)(X-z)$. Let $C_0=-\mathcal I(X^4Q)\ne0$,
$L=\mathcal I(G)$, $Q_0=Q(\eta)$ and
$K=C_0G(\eta)/(Q_0V(\eta))$.
The paid lower-defect moments remove the four old exceptional weights.
On the five marks the weighted $(x-\eta)D_4-Q$ mass is $C_0/H'(u)$,
by its first five moments. In particular every mark is live.

For $A_u=w_uG(u)$ at the off-grid rows, scalar interpolation
and the base $D_4$ moment give
$$
 A_y+A_z=L,\qquad A_y(z-\eta)+A_z(y-\eta)=K,\qquad
 B_i=b_i^0-\frac{K+L(\eta-x_i)}{(y-x_i)(z-x_i)G'(x_i)} .
$$
Here $B_i$ is the pooled old-clock mass. Interpolating on the old
hull pays through degree eight and testing $G$ pays degree nine.
The second relation uses the cardinal error
$Q_0G(X)/(G(\eta)(X-\eta))$ of $Q(X)/(X-\eta)$ and the
partial-fraction sum $\sum_{u:H(u)=0}1/[H'(u)(u-\eta)]=-1/H(\eta)$.

For $i=0,1$, choose the cubic $q_i$ by the four reads
$q_i(\eta)=\eta^iG_7(\eta)/Q_0$, $q_i(r)=0$ and
$q_i(u)=-u^iG_7(u)/E_u$ at $u=s,t$, where $E_u=C_0/(B_uH'(u))$.
Use the actual stage input $U_i=p_i(x)+q_i(x)D_4$,
$p_i=(X^i G_7-q_iQ)/(X-\eta)$. Add a pure correction in
$D_2,D_3,xD_3,x^2D_3$ to zero the four old low exceptions.
The input vanishes at all old rows and the replica. On the
*original* seed its values at supported old rows instead equal
$x^iG_7(x)/(x-\eta)$. By archived order nine and signed D(1),
$$
 \ell_i=\mathcal I((J-I)p_i)
 = (a-s)s^i A_s^0+(a-t)t^i A_t^0,\qquad
 A_u^0=b_u^0G_7(u)/(u-\eta),\qquad Jf(X)=\int_0^X f .
$$

Set $R(Y)=K-L(Y-\eta)$ and
$e_i(Y)=Y^iR(Y)-C_0 q_i(Y)/(Y-r)$. At $y$ the inputs equal
$e_i(y)$ times the same nonzero factor $G_7(y)/[(y-\eta)R(y)]$.
A linear combination also zero at $y$ is supported only at the
last row. There $T-I$ kills the input, so its grade-eight
primitive read requires $e_1(y)\ell_0-e_0(y)\ell_1=0$.
But $e_i(\eta)=0$ and at $u=s,t$ the pooled mass formula gives
$e_i(u)=u^i b_u^0 G'(u)P(u)$, where $P(X)=(X-y)(X-z)$.
Interpolating these three values yields
$$
 e_i(Y)=(Y-\eta)[s^i A_s^0P(s)(Y-t)+t^i A_t^0P(t)(Y-s)] .
$$
Thus the required read is exactly
$-(s-t)^2 A_s^0 A_t^0(y-\eta)(y-s)(y-t)(a-z)$.
It forces the actual last clock to equal the old terminal clock,
contrary to the off-grid hypothesis.

Run `python3 -B frozen_receiver.py tableau.json.gz --signed-terminal`. The checker
verifies the literal signed identity in the exact trace-dual
basis, reusing the old graph certificate and checking its pole
and clock guards at the fixed archive place. No new clock is reduced.
