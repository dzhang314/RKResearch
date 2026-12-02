# A literal real 20-stage order-13 DIRK with a localized-origin half-trapezoid fold

This is a new actual **20-stage ordinary DIRK of exact order 13**,
after the [separate exact order-12 tableau](../dirk14-degree-seven-half-trapezoid-zero-sixth-order12/README.md).
The construction is a waypoint in the width-twenty DIRK14 search;
it does not improve the project's
[18-stage real order-13 endpoint](../dirk13-eighteen-repeated-pair-real/README.md)
or give order fourteen. The normalized original order-14 bush
$14b^\mathsf Tc^{13}-1$ lies strictly between
$1.08253\cdot10^{-6}$ and $1.08255\cdot10^{-6}$.

The proof below is algebraic, with an outward real existence and
pivot certificate. The independent literal replay encloses all
**20,299** rooted conditions through order thirteen. Zero
conditions follow from the algebra, not from interval containment.

## Exact geometric construction and its two contacts

Use the first eleven actual rows of the
[old Jacobi bank](../dirk14-degree-seven-half-trapezoid-local-origin-old/README.md)
and the same nonzero polynomial $S$ there. Write $X=1-c$.
The first four measured old $X$ values have monic hull $B_4$;
they include $0$ and $1$. Write $v$ for the freely selectable
fifth measured old label and $z$ for the last proper new label
in reverse chronology. Set

$$
 \mu(t)=B_4(t)(t^2-s t+p)=B_4(t)(t-v)(t-z).
$$

For each prospective $(s,p)$ solve for the monic polynomial
$P=t^4+a_3t^3+a_2t^2+a_1t$ using the three conditions
$\int_0^1\mu P\,P_2=0$. The remaining two shape equations are

$$
 \Phi_j(s,p)=\int_0^1\mu(t)\,t^j J_XP(t)\,dt=0,\quad j=0,1,
 \qquad J_X f(t)=\int_0^t f(r)\,dr .
$$

The replay certifies a two-coordinate root on the closed
sup-radius $10^{-98}$ box about the two rational centers given
in the source. The three linear pivots are live on this box.
For its fixed rational preconditioner the residual displacement
is less than $10^{-101}$ and the sup derivative norm of the
fixed-point map is less than $10^{-50}$. Thus the map is a
contraction into the box; its preconditioner is invertible,
and the fixed point solves the actual two equations. The
quadratic $t^2-st+p$ has two real distinct roots $v<z$ in
$(0,1)$, with live discriminant. The approximate labels
$v=.315425,\ z=.540514$ are only for orientation.

Put $B=B_4(t)(t-v)$ and let $x_6$ denote the penultimate
proper new clock. The cubic for $x_6$ is

$$
 \Psi(x_6)=m_1m_3m_4-3m_2^2m_4+2m_2m_3^2=0,\quad
 m_j=\int_0^1 B(t)(t-z)(t-x_6)t^j\,dt .
$$

It has strictly opposite outward signs at the stated rational
endpoints (sup-radius $10^{-84}$) and live negative derivative
throughout. Take that real root, near $.968793$.
Take the first four proper new labels $x_i=i/7$, $1\le i\le4$,
and solve the fifth $x_5$ by the degree-twelve hull equation:
if $L=B(t)(t-x_6)(t-z)\prod_{i=1}^4(t-i/7)$, set
$x_5=\int tL/\int L$. Its actual separation and every scalar
denominator and weight are guarded. The twelve distinct
measured scalar sites carry their exact cardinal weights,
hence integrate through degree eleven and through twelve by
$\int L(t)(t-x_5)=0$. Split the mass at $X=0$ equally between
the old physical copy and a new first reverse physical origin.
The five old and eight new output weights are individually live.

Place the twelfth old row at $c=1-v$ by the old bank's actual
$P_6+F_7$ solve. It integrates $P_6$, kills $F_6$, and pays
$A_od=S$ at this actual row, where $d=c^3h$ is the true
$F_7/F_6$ generator. No old scalar moment is used as a
substitute for that row. The old decoder $D$ on $P_7+F_6$
is live, with $\lambda=[c^7]D(d)\ne0$.

## Why the fifth and last contacts are literal chronological tests

Let the seven proper new nodes have monic hull $Q_7$.
On them put $\theta_i=1/(B(x_i)Q_7'(x_i))$, and let
$\theta_0=0$ at the actual new reverse origin. Signed
barycentric interpolation gives
$\theta P_a\perp BP_b$ whenever $a+b\le5$.
Here the real weights are $w_i$, including the new origin.
Put $\omega_i=w_i/\theta_i$ on a proper label. Its true
cardinal identity is
$\omega_i=\int B(t)Q_7(t)/(t-x_i)\,dt$.

On the first six available physical inputs (origin plus the
first five proper labels), the seven features
$P_3+(\theta/w)P_2$ have rank six; the replay guards the
minor omitting the quadratic scalar column. A feature
relation is $p(t)+(\theta/w)q(t)$ with $p\in P_3$, $q\in P_2$
and $p(0)=0$. On the first five proper sites this amounts to
$\omega_i p(x_i)+q(x_i)=0$. By their own five-site cardinal
formula, this is equivalent to
$\sum\omega_i x_i^j p(x_i)/C_5'(x_i)=0$ for $j=0,1$,
with $C_5=\prod_{i=1}^5(t-x_i)$. The combined target
of this relation has reciprocal-$\theta$ correction of
degree at most three, fixed by the four preceding proper
rows where its target vanishes. The fifth row therefore
has the additional consistency condition
$\sum\omega_i J_Xp(x_i)/C_5'(x_i)=0$. These sums are
exactly the continuous moments for
$B(t)(t-x_6)(t-z)$, because every polynomial tested
has degree at most four on these five cardinal sites.
The three-by-three determinant for the coefficients of
$t,t^2,t^3$ in $p$ is $-\Psi/12$. This proves the
undivided omitted fifth read using the guarded rank-six
minor; it does not tune an earlier output height.

For the last contact, consider $t^4$ on the first seven
physical donors (origin plus six proper). Its representation
in $P_3+(\theta/w)P_2$ has scalar part $t^4-P(t)$.
Indeed $P(0)=0$, and its three proper marker-cofactor
tests are $\sum \omega_i x_i^jP(x_i)/C_6'(x_i)=0$,
$j=0,1,2$, with $C_6=\prod_{i=1}^6(t-x_i)$.
For degrees at most five, cardinal interpolation puts
these sums equal to $\int\mu(t)t^jP(t)$ exactly. The
degree-six case differs by a multiple of
$\int\mu C_6$, also zero by the actual degree-twelve
hull equation. The rank-seven feature system over
the first seven donors is live.

Consequently on all earlier outputs the true raw
fourth defect, paired with $BP_2$, has the contribution
$-\sum w_i J_XP(x_i) B(x_i)q(x_i)$ for any $q\in P_2$,
up to terms already killed by lower defects and the
three marker actions. The same representation is
used on the last row before its self tap is added.
The remaining freedom contributes only a scalar
multiple of $B(z)q(z)$. Scalar degree twelve turns the
sum into $\int B J_XP\,q$. For $q(t)=q(z)+(t-z)r(t)$,
$r\in P_1$, the two weighted terms with $(t-z)r$
vanish by $\Phi=0$. Thus a single last **physical**
null tap, guarded in the replay, pays all three actual
fourth-defect tests. No rank-three claim about three
purported independent early tap controls is needed.

## Raw reverse construction and original fold

In reverse order construct $\widehat A$ with its first row
zero. Let $M=\operatorname{diag}(w)\widehat A\operatorname{diag}(w)^{-1}$
and $D_j=M(wX^j)-wX^{j+1}/(j+1)$. Set $D_0=D_1=0$,
and set $H=D_2=\kappa\theta$ with the height of the
first literal proper trapezoid, $\kappa\theta_1=w_1x_1^3/6$.
Choose $D_3\in\theta P_2$ through its first two proper
causal values and take its third value zero. The first three
proper rows use only their actual scalar primitive features.
For the fourth proper row prescribe $M H\in\theta P_2$,
interpolating the preceding three proper values; its original
one-dimensional null tap pays this actual extra read.
Calibrate the three outputs of $M(\theta P_2)$ from the
first four actual proper rows in $\theta P_3$.
Each subsequent row pays the four scalar and three marker
features, with the fifth and last special steps proved
above. This gives the true graded tests

$$
\begin{aligned}
 D_2&\perp BP_4,&D_3&\perp BP_3,&D_4&\perp BP_2,\\
 M D_2&\perp BP_3,&M(XD_2)&\perp BP_2,&
 M^2D_2&\perp BP_2,&M D_3&\perp BP_2 .
\end{aligned}
$$

For example, $D_3,XD_2,MD_2$ all belong to $\theta P_2$,
and its actual $M$ output belongs to $\theta P_3$.
This is a property of the reconstructed rows, not only
a count of available conditions.

Set $N=M^\mathsf T$ in reverse coordinates, then reverse
both indices for the forward order. Put $u=D(d)|_{\rm new}$.
With $w_0$ the live new origin weight, set
$\delta=-\int S/w_0$. Specify the actual new $k_7$ by

$$
 \lambda k_7=S|_{\rm new}-JD(d)|_{\rm new}+Nu+\delta e_0,
 \qquad Jf(c)=\int_0^c f(t)\,dt .
$$

The literal new block is $EJD+N(v_n-EDv_o)+k_7[c^7]Dv_o$.
There is no introduced sixth print. The replay constructs all
twenty physical lower-triangular rows and checks the true
clock sums and the independent live weights. The two physical
copies at $c=1$ have their own different rows.

## Why the actual ordinary order is thirteen

The old and new measured profiles are pure through size
seven. Through size eight the true new residuals lie in
$BP_2+\mathbb R e_0$: the old shallow polynomials lie in
$BP_2$, all measured sixth prints are zero, and the single
extra size-seven class $d$ has actual unary residual
$S-D(A_od)+\delta e_0$ by the preceding definition of
$k_7$. The scalar polynomial there is in $BP_2$ because
the measured old $A_od=S$.

The exact seventh-print birth is
$\lambda\Gamma_7=U+Nu+R$ with $R\in BP_2$, as proved
in the [old Jacobi transfer](../dirk14-degree-seven-half-trapezoid-local-origin-old/README.md).
Since the first actual reverse origin row is zero,
$N e_0=Xe_0=0$. The true grade-nine residuals therefore
lie in $BP_3+NBP_2+\mathbb R e_0$ by the literal pad
and unary commutators. At grade ten they lie in
$BP_4+NBP_3+XNBP_2+N^2BP_2+\mathbb R e_0$.
The only extra small-sibling case at size ten has a size-seven
child and siblings of total size two; the ordinary $C(2)$
identity makes that actual sibling product a constant
times the two-leaf clock pad. No tree here can have two
heavy children. Hence the displayed transpose tests give
$D_2\perp Z_{10},D_3\perp Z_9,D_4\perp Z_8$ on the
genuine residuals. All these covectors are zero at the
actual reverse origin.

Extend the old $d$ by its true zero new part. Then
$b^\mathsf T X^j A d=0$ for $0\le j\le5$
from the Jacobi moments of $S$ and the single origin
correction. For $j\le4$, the paid true $D_j\perp u$
then gives zero complete weighted seventh print by
integration by parts through degree twelve. Thus ordinary
weighted unary comparison holds for every needed grade
with $j\le4$. For $j=5$ only size-seven inputs can occur.
They decompose into their pure scalar sixth power,
$F_6$, and the $d$ direction. The first has exact weighted
primitive within degree twelve, the $F_6$ part has no
measured output, and the actual $d$ term has its zero
fifth moment as just proved. There is no independent
$D_5$ requirement: its role cancels against the true
printed highest pad. This handles the original top
weighted test without assuming degree-thirteen quadrature.

A root through order thirteen has at most one child of
size at least seven. Expand its other children's pure
product into powers of $X$ and use the just-proved
weighted unary comparison. On the right, the heavy child
is replaced by its own smaller children and extra leaves
at the root. Induct on greatest child size, starting
from pure scalar quadrature. This proves every original
ordinary condition through thirteen. The independent
strict bush above shows exact order thirteen.

## Replay

Requires Python, SymPy, python-flint, and the immutable
old Jacobi sibling and its two upstream old-bank sources.
The common root boxes, signs and triangular stage
reconstruction are included in the replay.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py --all-trees | diff -u expected.txt -
```
