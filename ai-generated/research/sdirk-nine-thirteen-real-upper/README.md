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

## Two old fourth-column changes do not suffice for three clean appends

Keep the archived thirteen clocks and columns $Ac,Ac^2$. Allow $Ac^3$
to change on at most two of the nine supported old rows. Append three
C(3)-clean rows after all old rows. This cannot give ordinary order
ten. Replicas, a new row at the old graph pole $\eta$, signed or zero
weights, and changes to the higher taps are allowed. The old first row fixes
$\gamma$; this is not an unrestricted sixteen-stage lower bound.

### Signed terminal inheritance

The paid $D_2,D_3$ moments kill the four old exceptional weights (the
new rows are C(3)-clean). The five-mark argument above then forces
two changed live old clocks $s,t$ and three live new clocks $u,y,z$ in
chronological order, all five distinct. On these marks the weighted
$E=(x-\eta)D_4-Q(x)$ masses equal $C_0/H'(v)$, by the five moments,
where $C_0=-\mathcal I(X^4Q)\ne0$ and
$$
 G=\prod_{v\,\text{old supported}}(X-v),\quad
 G_7=G/((X-s)(X-t)),\quad W=(X-u)(X-y)(X-z),\quad
 H=(X-s)(X-t)W.
$$
Let $A_j=w_jG(j)$ for each new row, $L=\mathcal I(G)$,
$Q_0=Q(\eta)$, and $R(X)=\sum_j A_j W(X)/(X-j)$ (polynomial
quotients). Scalar cardinal interpolation and the test $G$ give the
old physical masses $B_v=b_v^0+R(v)/(W(v)G'(v))$ at $v=s,t$
(and pooled old-clock masses by the same formula at nonreplicated
old clocks), and $\sum_j A_j=L$. At a new replica $A_j=0$.
The base $D_4$ moment gives $R(\eta)=-C_0G_7(\eta)/Q_0$:
when no new row is at $\eta$, the old cardinal error of $Q/(X-\eta)$
is $Q_0G(X)/(G(\eta)(X-\eta))$ and the marked partial fractions
sum to $-1/H(\eta)$ at the inverse clock offsets. At a new pole,
$E_\eta=-Q_0$ gives $w_\eta=-C_0/[Q_0H_0(\eta)]$, $H_0=H/(X-\eta)$,
and the same $R(\eta)$ follows directly. Here $\eta$ is distinct
from all thirteen old clocks. At any new off-grid row $j$,
$E_j=C_0G_7(j)/R(j)\ne0$.

The literal old archive satisfies signed D(1),
$(b^0)^\top(T-I)=(b^0)^\top\operatorname{diag}(a-x)$ with
$a=x_{13}=\gamma^{-1}-1$. For $i=0,1$, use $F_i=X^iG_7$, and
interpolate $q_i$ of degree at most three at $\eta,s,t,u$, with
$q_i(\eta)=F_i(\eta)/Q_0$ and $q_i(v)=-F_i(v)/E_v$ at the
three other sites (the Hermite read for $u=\eta$ is below). The grade-seven input
$U_i=p_i(x)+q_i(x)D_4$, $p_i=(F_i-q_iQ)/(X-\eta)$, is zero
on the whole old prefix and first new row after the same
zero-model $D_2,D_3,xD_3,x^2D_3$ correction as above. For a
replica $u$, its equation simply reads $q_i(u)=0$. On the
original supported rows the input instead reads $F_i/(x-\eta)$.
Archived order nine and signed D(1) give its formal primitive read
$$
 \ell_i=\mathcal I((J-I)p_i)
 =(a-s)s^i A_s^0+(a-t)t^i A_t^0,\qquad
 A_v^0=b_v^0G_7(v)/(v-\eta).
$$
Set $e_i=X^iR+C_0q_i$ and $P(X)=(X-y)(X-z)$. The cubic
$e_i$ has zeros at $\eta,u$ (including when $u$ is a replica)
and values $-v^i b_v^0G'(v)W(v)$ at $v=s,t$. Thus
$$
 e_i(X)=-(X-\eta)(X-u)
 [s^iA_s^0P(s)(X-t)+t^iA_t^0P(t)(X-s)].
$$
For $y\ne\eta$, the actual $U_i(y)$ equals $e_i(y)$ times a common
nonzero factor, $G_7(y)/[(y-\eta)R(y)]$ off-grid or
$E_y/[C_0(y-\eta)]$ at a replica. Cancel that row using the two
inputs. Only the last row may remain, and $T-I$ kills that
column. The grade-eight read gives
$$
 0=e_1(y)\ell_0-e_0(y)\ell_1
  =(s-t)^2 A_s^0 A_t^0 (y-\eta)(y-u)(y-s)(y-t)(a-z).
$$
If a new row is a pole, the missing evaluation is a literal
Hermite read. Subtract the old and new base $D_4$ moments, using
the polynomial $(Q-Q_0)/(X-\eta)$ and the old cardinal for
$1/(X-\eta)$ with value $-G'(\eta)/G(\eta)$ at $\eta$.
The new nonpole reciprocal sum minus the old sum is
$w_\eta G'(\eta)/G(\eta)+G(\eta)^{-1}\sum_{j\ne\eta}A_j/(j-\eta)$,
where $j$ ranges over new rows and replicas have $A_j=0$.
The finite part of $1/H$ at $\eta$ is
$-H_0'(\eta)/H_0(\eta)^2$, so the other marks' sum at the inverse
offsets has the opposite sign. Substituting $w_\eta$ gives its
actual fourth defect
$$
 \delta_\eta=Q'(\eta)+Q_0\left[
 \frac{H_0'}{H_0}-\frac{G'}G
 -\frac{1}{A_\eta}\sum_{j\ne\eta}\frac{A_j}{j-\eta}\right]_{\eta}
 =Q'(\eta)+Q_0\left[\frac{R'}R-\frac{G_7'}{G_7}\right]_{\eta}.
$$
The second equality follows by differentiating the polynomial
$R$ and cancelling the two changed clock factors. Consequently
$U_i(\eta)=F_i'(\eta)-Q_0q_i'(\eta)+q_i(\eta)(\delta_\eta-Q'(\eta))
=-Q_0 e_i'(\eta)/C_0$.
At $u=\eta$ the zero input uses $q_i'(\eta)$ instead of a distinct
fourth read, giving the required double zero of $e_i$. At
$y=\eta$ the terminal read uses $e_i'(\eta)$; differentiate the
factor $(X-\eta)$ in $e_1(X)\ell_0-e_0(X)\ell_1$ while
holding $P(s),P(t)$ fixed. This drops just the factor $y-\eta$
from the displayed determinant. If $z=\eta$, the first two reads
are unchanged and the determinant would force $\eta=a$.

Thus in all cases the **actual** last clock is $a$. Three replicas
fail $L\ne0$. With just one off-grid row, $R(\eta)$ requires
$Q_0 L\prod_{v\,\text{four marked old clocks}}(\eta-v)=-C_0G(\eta)$.
The fixed archive check rules out that product: at the
characteristic-193 place the required residue is 78, absent
from all 126 four-subsets. So $u,y$ must both be off the nine
old supported clocks, and $s,t\ne a$.

### Two physical prefix cuts and a fixed-place exclusion

Write $S=u+y$, $P_0=uy$ and
$K=C_0G(\eta)/[Q_0(\eta-a)(\eta-s)(\eta-t)]$.
For either changed site $v$, with $w$ the other one, its
actual interpolation datum $-F(v)/E_v=-F(v)B_vH'(v)/C_0$ uses
$$
 B_vH'(v)=(v-w)(v-a)\left[
 b_v^0(v^2-Sv+P_0)-\frac{K+L(\eta-v)}{G'(v)}\right].
$$
The same mass formulas give
$A_u=(K-L(u-\eta))/(y-u)$, $A_y=L-A_u$ and
$w_j=A_j/G(j)$ for $j=u,y$.

The causal cut above works at any row: a prefix-zero input
has $(T-I)U=0$ through the next row, and a mask of all later
clocks then pays $\mathcal I(P(J-I)p)=0$ within the grade budget.
At the first appended row, use $F=G_7$ and quadratic $q$ matched
at $\eta,s,t$ with the same data as above. The grade-six input
is zero on all thirteen old rows, so the quadratic mask
$(X-a)(X-y)$ pays the grade-nine read. Variation of $p$ with
$S,P_0$ is $Q$ times an affine polynomial; the $J-I$ adjoints of
$1,X$ have degree at most two. Thus only the monic quadratic
mask coefficient sees this variation. The read is bilinear
$c_0+c_u u+c_y y+c_{uy}uy=0$.

The second cut uses the **actual old row 12**, masking its four
later rows by the cubic $P_3=(X-a)(X-u)(X-y)$. If old12 was
changed, use $F=G_7/(X-a)$ and linear $q$ matched at $\eta$
and the earlier changed site. Its grade-five input already
vanishes on the first eleven rows, giving one affine read
in $S,P_0$. Otherwise remove the old12 factor from this $F$,
obtaining the five unchanged supported labels' hull $G_5$ in
the first eleven rows. Use $F_i=X^iG_5$, $i=0,1$, and linear
$q_i$ matched at $\eta,s$. With the same zero-model corrections,
only the other changed row $t$ may still be nonzero. Put
$r_i=q_i(t)+F_i(t)/E_t$ and $d_i=\mathcal I(P_3(J-I)p_i)$.
The input $r_1U_0-r_0U_1$ cancels that row and pays
$r_1d_0-r_0d_1=0$ at grade $5+1+3=9$, without dividing by
either mismatch. Each $r_i,d_i$ is affine in $S,P_0$:
variation of $p_i$ is a scalar multiple of $Q$, orthogonal
to the $J-I$ adjoints of powers through degree two. These
adjoints are $(D^{j+1}-X^{j+1})/(j+1)-X^j$ for $D=1/\gamma$.

Use the first cut to solve $u=N(y)/D_1(y)$ with affine
$N,D_1$. Their coefficient determinant is nonzero, so a
zero denominator cannot satisfy the first cut. Substitution
$S=(yD_1+N)/D_1$, $P_0=yN/D_1$ gives a polynomial of degree
at most two or four from the second cut, respectively. At the
fixed simple place $(983,618,835)$ for the original archive,
the checker treats both assignments of the old12 root in
its physical pair, with complete blocks on all other prefixes.
This covers 14 placements with old12 changed and 42 with both
changes earlier. Neither causal cut divided by $u-\eta$ or
$y-\eta$: their inputs use the changed old defects only, and
the new rows enter the masks by clock. The checker certifies
the leading coefficient and Möbius determinant, then both
pole-offset units in the candidate quotient. This rules out a
pole before evaluating any new defect there. It also checks
the other denominators and the paid square $b^\top (x-a)D_4^2$ (both
terminal-clock weights masked).
The square is a unit in every monic residue quotient, although
order ten would require zero. The check also reconstructs the
literal old-row inputs there from $-F(v)/E_v$ and verifies both
causal readouts.

The simple seed place lifts to the archive coefficient field
with the block roots; each pair splits simply, and the two
possible old12 images are checked. Over that local ring the checked leading
coefficient makes the candidate polynomial monic. The resulting
algebra is finite free. A residue unit has a unit multiplication
determinant, hence the corresponding element is invertible over
the archive's characteristic-zero extension as well. Applying
this to each denominator and the square rules out **every**
extension root of the candidate polynomial, not merely new
clocks in the residue field.

Run `python3 -B frozen_receiver.py tableau.json.gz --terminal-cuts`.
It uses the original archive, exact signed D(1) in the trace-dual
basis and the two fixed-place checks, without reducing unknown
clocks. The earlier `--signed-terminal` command still checks just
the inherited signed identity and graph guards.
