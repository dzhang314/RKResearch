# One nonzero old/new overlap with six off labels cannot complete the real 12+8 fold

Use the real degree-seven twelve-old/eight-new decoder fold
and old hypotheses of the
[original rooted transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md):
five distinct literal old pure copies through size seven including
both endpoints, all old weight on them, the degree-seven decoder
with kernel $F_6$, old clock-padded ranks $5,6,7$, and the genuine old
sixth primitive defect zero at the two endpoints but nonzero at an
old pure copy. All eight new physical weights are individually
live. There are six distinct new numerical labels outside the old
pure labels, and exactly one shared label $s\ne0$ in $X=1-c$
coordinates. Therefore either the shared label has two copies and
all off labels are singletons, or the shared label is a singleton
and exactly one off label has two copies. This excludes both
multiplicities at ordinary order fourteen, including signed or
zero pools. The shared label $s=1$ is allowed; $s=0$ is only treated
below when the repeat itself is shared. Other overlap counts and
an unrestricted 20-stage tableau are not addressed.

Write $B$ for the five-copy old hull and $Z_m,W_m,N$
for the original rooted residual span, its annihilator and
the original new residual action, respectively. The true
transfer gives $BP_{m-6}\subset Z_m$ for $9\le m\le13$,
$XZ_m,NZ_m\subset Z_{m+1}$ for $m\ge8$,
$\gamma_6\in Z_8,\gamma_7\in Z_9$,
and two independent old degree-at-most-seven directions
in $Z_8$. It gives the original scalar rule through
degree thirteen, true printed sixth correction moments
through degree five, and true
$D_j=N^\top(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}$
for $0\le j\le5$. Polynomial evaluation is injective
on the six off-site labels even when a shared block
contributes zero to every $BP_i$ vector.

## The scalar compression with a shared block

Let $\mathcal L$ be the two-dimensional space of
vectors whose pooled value is zero at each **off**
label, with no condition on the shared coordinates.
If the pair is shared, $\mathcal L$ is the whole
two-coordinate shared block. Otherwise it is the
shared coordinate line plus the off pair's
zero-sum line. Since $B$ is live off the shared
label and $P_5$ interpolates six distinct labels,
$W_{11}\subseteq\mathcal L$. In contrast to the
fully disjoint case, a subspace of $\mathcal L$
need not annihilate the constant vector.

If a subspace $L\subseteq\mathcal L$ contains
$D_0,D_1$ and is invariant under $X,N^\top$,
use the rightmost-pivot section $E$ of the
[causal scalar compression](../dirk14-causal-linear-scalar-compression/README.md).
That section's construction uses only $X$ invariance
for its decomposition into clock blocks and its
rightmost-column rank scan: each pivot is solved
using earlier retained coordinates at the same
label. Thus $XE=EX'$ and $NE=EN'$ with lower
triangular $N'$ still hold even when $E\mathbf1$
is not $\mathbf1$ on the shared block.
Set $f=B^2$. The vector $f(X)\mathbf1$ lies in
$L^\perp$: at the shared block its value is zero,
and on every off block it is constant, where
all constraints have zero sum. In fact the section
reconstructs this exact vector from its retained
coordinates, so

$$
 E(f(X')\mathbf1)=f(X)\mathbf1.
$$

This justifies the needed factor despite any
failure of constant reconstruction on the
shared block. Consequently the reduced weights
$w'=E^\top w$ satisfy
$(w')^\top f(X')\mathbf1=\sum_{\rm new}w_iB(X_i)^2
=\int_0^1 B(X)^2\,dX>0$.
The projected defect identity $D'_j=E^\top D_j$
uses $XE=EX'$ and $NE=EN'$, not $E\mathbf1=\mathbf1$.
So $D'_0=D'_1=0$ and some reduced weight is live.
When $s\ne0$, zero is disjoint from all new
labels. The first live reduced reverse row then
has nonzero clock and its self cannot give both
true scalar equations. This compression proves
only that necessary contradiction, not rooted
transport of an arbitrary linear constraint.

## Exact adjoint rank and the actual scalar/marked actions

In reverse physical chronology let $M=N^\top$ and
$A=\operatorname{diag}(w)^{-1}M\operatorname{diag}(w)$,
both lower triangular. The first physical row at
nonzero clock $x$ has
$(D_1-xD_0)_1=w_1x^2/2\ne0$, so $W_{12}\ne0$.
If $W_{12}=W_{11}$, their common space
would be invariant under $X,M$ and the scalar
compression would apply. Therefore $W_{12}$
is one-dimensional and $W_{11}=\mathcal L$.
Also $M\mathcal L\not\subseteq\mathcal L$ by the
same compression. Take $H\in M\mathcal L\subset W_{10}$
with nonzero pooled projection on the off labels.
Its orthogonality to $BP_4$ gives the full six-site
cofactor there, so every off pooled $H$ component
is nonzero. The local block together with $H,XH$
forces $Z_9=BP_3$ by dimensions.

The true sixth printed correction polynomial
$S=K_6+\gamma_6$ then has degree at most eight,
agrees with the actual printed correction at
every weighted site, and has its literal old
endpoint zeros. If its degree is at most seven,
factor $S=X(X-1)R_5$ and test the true printed
moment against $R_5$. The signed scalar rule
is exact through the needed degree and the
real integral is $-\int X(1-X)R_5^2$;
this would make $S=0$, contradicting the live
old correction. Thus $\gamma_6$ contributes a third
independent direction to the two lower old ones
in $Z_8$. All are polynomials with factor $B$,
and six distinct off sites preserve their ranks.
Comparing dimensions with the true pads gives

$$
 W_{11}=\mathcal L,\quad W_{10}=\mathcal L+\mathbb RH,\quad
 W_9=\mathcal L+HP_1,\quad W_8=\mathcal L+HP_2.
$$

Subtract local directions to set $H=0$ on **every**
shared physical copy, and if the off label is
repeated, also set $H=0$ on its **first** reverse
physical copy. This does not change its off
pooled cofactor. Put $h=H/w$ with individual
nonzero weights. The genuine scalar and two
marked actions are

$$
 \begin{aligned}
 wAp&=wJp+HK(p)+V(p) &&(p\in P_5),\\
 wA(X^j h)&=H R_j(X)+V_j &&(j=0,1),
 \end{aligned}
$$

where $V(p),V_j\in\mathcal L$,
$K(t^i)=0$ for $i\le2$,
$\deg K(t^i)\le i-3$ for $3\le i\le5$ and
$\deg R_j\le j+1$. The marked laws are the
actual transpose unary pads of $X^jH\in W_{10-j}$.
In particular both the scalar and marked local
addenda disappear on all off singletons and when
weight-summing an off repeated family.

## Retap away real shared inputs, not their weights

Let $u_s$ be the numerical indicator of the shared
label, on all its physical copies. Then $w u_s\in
\mathcal L$; its original weighted action $w A u_s$
is $\alpha_s H$ modulo $\mathcal L$. Thus the
entire numerical donor tap at $s$ on an off
singleton, or its actual weighted average at
an off copy family with live pool, is
$\alpha_s g$, where $g=H/w$ or the pooled
$g=\overline H/\overline w$, respectively.
The available shared donors have actual zero
$h$ inputs by the chosen gauge. Their pooled
weight, if any, is never a divisor.

If a disjoint off label $q$ has a pair, define also
$u_q=\mathbf1_q-(\overline w_q/w_{q_2}) e_{q_2}$.
Its weighted vector lies in $\mathcal L$, so
its actual weighted action is $\alpha_q H$
modulo $\mathcal L$. Before $q_2$ it is exactly
the numerical indicator on every available input
at $q$, and after $q_2$ likewise if $\overline w_q=0$.

Process every off singleton and the virtual
actual weighted average at $q_2$ if the off
pair exists and has nonzero pool. Treat such
a virtual return as occurring at that physical
time, and stop before the first zero-pool off
return if there is one. Provided a first
proper row has been processed, normalize
its clock to $1$ (no real clock zero is available)
and use precisely the effective tap $\alpha_r g$
for each $r$ among the shared and optional
off repeated sources. From each numerical
tap at such a source subtract its effective
part and add $c_0g,c_1g$ to a single
auxiliary zero origin and its first proper
row, with $c_1=\sum_r\alpha_r r$ and
$c_0=\sum_r\alpha_r-c_1$ in the normalized
units. A shared tap is removed entirely. At an
unreturned off pair no tap remains either;
after its nonzero-pool return the virtual
proper donor is available, including self.
The physical chronology therefore makes all
auxiliary taps lower triangular.

Scalar action changes by $g\Xi(p)$ for
$\Xi(p)=c_0p(0)+c_1p(1)-\sum_r\alpha_r p(r)$.
It kills $1,t$. At its first singleton or
virtual return the new auxiliary matrix is
a true trapezoid with actual cubic height
$1/6$, while its original scalar action had
zero cubic defect. Thus $\sigma=\Xi(t^2)\ne0$,
and the new actual heights are $\widetilde h=\sigma g$,
live at every processed proper row by the
full off cofactor.

For marked preservation at any nonzero-pool
off pair donor, let $W$, $L$ denote the raw
combined tap and the true effective vertical
tap on that row. Its actual later-copy tap
is $(W-L)/m$ where $m=\overline w_q/w_{q_2}$,
also after the actual weighted averaging.
The earlier copy's height is zero and the
later one's true original height is
$\overline H_q/w_{q_2}$; hence the retained
tap $W-L$ times the virtual height
$\overline H_q/\overline w_q$ reproduces
the literal later-copy marked contribution,
also at its own self. Before return it
is absent. For the shared sources there is
no removed nonzero height. The added tap at
clock $1$ shifts both original marked output
multipliers by the constant $c_1g_1$.
Thus with $\mathcal K=(K+\Xi)/\sigma$ and
$\mathcal R_j=R_j+c_1g_1$ this is exactly
the two-mark narrow flag of the
[two-disjoint-pair cap](../dirk14-degree-seven-c2-two-disjoint-pairs-cap/README.md):
its cubic scalar multiplier is constant,
its quartic affine, and its quintic quadratic.
Its four-distinct-proper-row contradiction
uses those exact degrees and only the two
marked actions. If there is no off zero
pool, there are six processed proper labels,
giving the required contradiction. This
already covers either weight split of the
pair when that pair is at the shared label.

## If the off repeated family has zero pool

Take its original return at $q$. If no
prior proper row was processed, its donor
labels on the two physical rows can only
be $s,q$. Their unnormalized weighted scalar
row kills every $p\in P_2$ by the zero pool
and true off scalar grades. Hence its two
total numeric taps are zero by interpolation.
On these donors both actual inputs $u_s,u_q$
are numerical indicators ($u_q=1$ on its
two copies), so the original pooled marked
taps are both zero. This is impossible:
$\overline H_q\ne0$ and not both
$\alpha_s,\alpha_q$ vanish, because their two
weighted inputs span $\mathcal L$ and
$M\mathcal L\not\subseteq\mathcal L$.

Otherwise retap the original unnormalized
weighted sum of the two off return rows.
For each source $r$ remove $\alpha_r\overline H_q$
and add $c_0\overline H_q,c_1\overline H_q$
into origin and first proper. The shared
tap disappears exactly, and so does the
tap at the returned label, because its
zero pool makes $u_q$ the numerical indicator
on both original copies. The remaining
scalar functional is supported only on the
already available auxiliary proper labels
and origin, and evaluates to
$\sigma\overline H_q\mathcal K(p)(q)$.
Both normalizing factors are live.
With exactly one prior proper row this
functional kills $t(t-1)$, contradicting
$\mathcal K(t(t-1))=1$. With four or more
the narrow flag already failed.

With exactly two or three earlier proper
rows, this functional also has the actual
marked self identities of the narrow
lemma. Indeed for any $L_j\in P_5$
interpolating their $\widetilde h X^j$
values and zero at origin, the only piece
of true marked action removed at $q$ is
the later physical copy's self $d=A_{q_2,q_2}$:
the earlier height was gauged zero, and
the later height has unnormalized weighted
contribution $\sigma \overline H_q d q^j$.
The added first-proper tap supplies the
same constant $c_1 g_1$ as above.
Therefore
$\mathcal R_j(q)-\mathcal K(L_j)(q)=d q^j$
for $j=0,1$. This is an unchanged genuine
self, not a divided zero weight. The
two- or three-contact functional
contradiction in the same
[two-pair lemma](../dirk14-degree-seven-c2-two-disjoint-pairs-cap/README.md)
now applies at the distinct nonzero
label $q$. This excludes every off zero
pool without deleting a physical stage.

## Shared repeated origin, separately

If the unique shared label is $s=0$ and is itself
the doubled label, all six off labels are
singletons and $D_0,D_1,D_2$ vanish on them
by $BP_5\subset Z_{11}$. At the first
physical off row $x\ne0$, every available
earlier donor has numerical label zero.
The true linear primitive must fix its
self to $x/2$, and then the quadratic
primitive would be $x^3/2$ instead of
$x^3/3$. This direct contradiction does not
use any compression at a retained origin.
It does **not** handle shared origin with
a different repeated off label.

## Replay

Python 3 / SymPy checks the masked constant
projection, exact off-pair visible taps and
zero-pool self, and the degree and grade
budgets. Canonical inputs: original rooted
transfer `167e037e`, causal scalar compression
`0c0bec3f`, and narrow local flag / functional
obstruction at `ae0e2d6c`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
