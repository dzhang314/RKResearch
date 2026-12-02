# A literal rational 20-stage DIRK of exact order twelve with paired sixth prints

This is a full ordinary tableau on the
[nonzero-sixth-print old bank](../dirk14-degree-seven-half-trapezoid-paired-sixth-print-old/README.md).
It is the first complete tableau in this altered half-trapezoid
fold with the deliberately paired size-eight residuals. The
older [20-stage exact order-twelve tableau](../dirk14-degree-seven-half-trapezoid-zero-sixth-order12/README.md)
uses different old prints and a different late construction.
The project already has a smaller [real order-twelve upper bound](../../CURRENT.md);
this waypoint improves neither that bound nor the order-fourteen
upper bound. The original order-thirteen $c^2 A(c^9)$ test
fails strictly.

## Thirteen actual scalar sites and restored printed moments

Use the actual rational old branch $y=2/5$, with original
eleventh and twelfth clocks $1/3,9/10$, and rescale that
whole old tableau by $4/5$. Cubic and size-six defect columns
scale by powers $3,5$, and both $A_o\mathbf d$ and the sixth
print scale by power $7$. Their shared $\eta=-14/69$ stays
unchanged. The two physical pure/dirty copies at old numerical
clock $8/25$ remain distinct. Only the five measured old
copies receive nonzero output weights, as in the paired
old proof.

Put $X=1-c$ and let $B$ be the monic hull of the five
reflected measured old clocks. In actual reverse order,
choose the first seven new labels $0,1/7,\ldots,6/7$.
Their old-plus-new hull is $V=B\prod_{j=0}^6(X-j/7)$.
Choose the last one as
\[
 x_7=\frac{\int_0^1 X V(X)\,dX}{\int_0^1 V(X)\,dX}.
\]
The divisor, all thirteen numerical separations and all
thirteen cardinal weights are strictly nonzero, checked
exactly. The scalar rule on the hull $V(X)(X-x_7)$ is
interpolatory through twelve and exact through thirteen
by the zero integral of that hull. There is one actual
new reverse origin and no measured old overlap.

On the new physical coordinates, set the actual sixth
print at the origin to zero. Solve all seven remaining
values $\mathbf k_6$ from the genuine complete sixth-print
moments
\[
 \sum_{\mathrm{new}} w_i X_i^j(k_6)_i
 =-\sum_{\mathrm{old}} b_iX_i^j(\rho_6)_i
 \qquad(0\le j\le 6).
\]
This is an invertible signed Vandermonde system. For the
degree-seven old decoder $D$, write
\[
 \mathbf u=ED(\mathbf d),\quad
 \mathbf v=ED(c\mathbf d),\quad
 \mathcal L=\operatorname{span}(\mathbf u,\mathbf v),\qquad
 \mathbf R=\mathbf k_6-ED(\boldsymbol\rho_6).
\]
The actual $\mathbf R$ is **not** in $BP_2+\mathbb R\mathbf e_0$:
the restriction to the seven proper rows gives a fourth
independent column beside $BP_2$. Thus no localized-origin
ansatz is used to pay these moments.

## Actual chronological raw rows

The actual weighted reverse matrix $M$ is
$\operatorname{diag}(\mathbf w)\widehat A
\operatorname{diag}(\mathbf w)^{-1}$, with
$\widehat A$ lower triangular in reverse chronology.
For $j\ge0$ use the original
$\mathbf D_j=M(\mathbf w X^j)-\mathbf wX^{j+1}/(j+1)$.
The first reverse row is zero. Solve $\mathbf H=\mathbf D_2$
with zero origin entry, the genuine first trapezoid height
$H_1=w_1x_1^3/6$, and the six exact constraints
\[
 \mathbf H\perp BP_3,\quad
 \mathbf H\perp\mathbf R,\quad
 \mathbf H\perp X\mathbf R .
\]
These have a live six-coordinate solve after the two
chronological entries are fixed.

The first and second proper rows are determined by the
constant, linear and (where it is independent) quadratic
primitive targets. They determine the first two proper
entries of $\mathbf G=\mathbf D_3$ and
$\mathbf S=M\mathbf H$ by actual taps. Set the third
proper $\mathbf G$ entry to zero and solve its remaining
three read constraints against $\mathbf u,\mathbf v,\mathbf R$.
The cubic read then makes the third proper row unique,
and its actual $\mathbf S$ value is retained. Complete
$\mathbf S$ with the same three read constraints. The
replay only uses genuine free coordinates in these
two completions; their minors are live.

All later rows use the live feature set $P_3+\mathbf H/\mathbf w$
on the first five actual available columns. It prescribes
$\mathbf D_0=\mathbf D_1=0$, $\mathbf D_2=\mathbf H$,
$\mathbf D_3=\mathbf G$, and $M\mathbf H=\mathbf S$.
On the last row a literal null adjustment on these
features uses its actual self to pay the remaining
$\mathbf D_4^\mathsf T\mathbf u=0$. The corresponding
quartic read coefficient is nonzero. No earlier row
or previously paid marker changes. Thus the raw rows
satisfy exactly
\[
 \mathbf G,\ M\mathbf H\perp \mathcal L+\mathbb R\mathbf R,
 \qquad \mathbf D_4^\mathsf T\mathbf u=0
\]
along with the displayed $\mathbf H$ conditions.

Put $N=M^\mathsf T$, then reverse both indices for actual
forward chronology. With $\lambda=[c^7]D(\mathbf d)\ne0$,
set the original seventh correction by
\[
 \lambda\mathbf k_7=(\eta-[c^6]D(\mathbf d))\mathbf k_6
                              -EJD(\mathbf d)+N\mathbf u .
\]
The old-to-new block is the literal fold
$EJD-NED+\mathbf k_6[c^6]D+\mathbf k_7[c^7]D$.
The replay verifies all physical row sums, triangularity,
and the actual identities $\rho_6|_{\mathrm{new}}=\mathbf k_6$,
$\rho_7|_{\mathrm{new}}=\mathbf k_7$, and
$(A\mathbf d)_{\mathrm{new}}=\eta\mathbf k_6$.

## Original ordinary order, and its first unpaid size

The measured stage profiles are pure through seven as in
the paired old proof. In that notation, actual $Z_7$ lies
in $\mathbb R\mathbf u$, and actual $Z_8$ lies in
$\mathcal L+\mathbb R\mathbf R$. At grade nine the shallow
profiles with all children through six are pure on the
measured coordinates. Their residuals are in $BP_3$:
their pure polynomial has degree at most eight and the
decoder reproduces the old measured values.

The true clock commutator
$cD(v_o)-D(cv_o)$ has degree at most eight and vanishes
at all measured old coordinates. The actual unary
update has the form
\[
 Z(Av)=NZ(v)+\mathbf R[c^6]D(v_o)
                  +\boldsymbol\Gamma_7[c^7]D(v_o)+P(v_o),
 \qquad P(v_o)\in BP_2 .
\]
Indeed, after subtracting the two actual old correction
prints from the old row action, it is $JD(v_o)$ at old
measured coordinates, and the degree-eight leading terms
cancel. Here
$\boldsymbol\Gamma_7=\mathbf k_7-E(D(A_oc^7)-c^8/8)$
is the actual seventh-print birth. Apply the update to
$\mathbf d$ and use its paired residual:
\[
 \lambda\boldsymbol\Gamma_7
  =\eta\mathbf R-ED(A_o\mathbf d-\eta\boldsymbol\rho_6)
        +N\mathbf u-\mathbf R[c^6]D(\mathbf d)-P(\mathbf d).
\]
A grade-nine profile with one size-seven child and a leaf
uses the clock update. The only other nonshallow case is
one size-eight child, using the unary update. These
exhaust the shapes, yielding
\[
 Z_9\subset BP_3+\operatorname{span}(\mathbf R,X\mathbf R)
                      +N(\mathcal L+\mathbb R\mathbf R).
\]
The actual raw tests above therefore give
$\mathbf D_2\perp Z_9$, $\mathbf D_3\perp Z_8$ and
$\mathbf D_4\perp Z_7$.

The complete sixth-print moments through power six are
zero. The complete seventh-print moments through power
four are zero as well: apply the literal folded weighted
row to the true input $\mathbf d$ extended by zero.
This input has zero measured values and residual
$-\mathbf u$; its true output is $\eta\boldsymbol\rho_6$
on measured coordinates. After the paid
$\mathbf D_j^\mathsf T\mathbf u=0$ and the original
scalar integration-by-parts identity, the nonzero
$\lambda$ forces the seventh moments. The replay also
checks those moments independently on the original
physical coefficients.

For a stage profile $v$ of size $m\ge7$ and $m+j+1\le12$,
weighted unary comparison is now exact:
\[
 b^\mathsf T X^j Av=\frac1{j+1}b^\mathsf T X^{j+1}v.
\]
The residual error is the paid $\mathbf D_j^\mathsf T Z(v)$,
the two printed moment terms vanish, and the remaining
decoder polynomial part integrates by parts; all scalar
degrees are at most twelve here. A root through size
twelve has at most one child of size at least seven.
Expand its other children's pure product in powers of
$X$ and use the weighted comparison. This replaces the
heavy child by its smaller children and additional leaf
powers. Induction on greatest child size gives every
ordinary condition through twelve; the all-small case is
the actual scalar quadrature. Independently, the replay
checks all **7,813** original rooted conditions through
twelve in exact rational arithmetic.

The original order-thirteen tree with a size-ten bush
child and two other root leaves needs $b^\mathsf T c^2
A(c^9)=1/130$. Its actual defect lies strictly between
$14500/10^{12}$ and $14501/10^{12}$. Thus the tableau
has exact ordinary order twelve, even though the scalar
rule has degree thirteen. Pure-child trees with all
root children of size at most six remain paid through
size fourteen by the same scalar rule. The replay checks
all 1,301 and 1,983 such original trees at sizes thirteen
and fourteen, respectively. This is a partial higher-order
condition, not ordinary order thirteen or fourteen.

## Replay

Python/SymPy and python-flint, with the two pinned old
source leaves. No finite residue inference or floating
point is used.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py --all-trees | diff -u expected.txt -
```
