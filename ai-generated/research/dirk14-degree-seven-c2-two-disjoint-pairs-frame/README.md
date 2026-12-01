# Two disjoint repeated pairs: exact reverse ranks and early chronology

Use the real 12-old/8-new degree-seven decoder fold and old
hypotheses of the
[one-disjoint-repeat frame](../dirk14-degree-seven-c2-one-disjoint-repeat-frame/README.md):
five literal pure old copies through size seven with both endpoints,
all old weight supported there, the square decoder with kernel
$F_6$, the old clock-padded ranks $5,6,7$, and the true sixth old
primitive defect zero at both endpoints but nonzero at some pure
copy. In this leaf the eight new physical weights are all
individually nonzero, but the new numerical labels consist of
**two doubly occurring clocks and four singleton clocks**, all
six disjoint from the old pure labels. Pair pools may be zero.
A putative real ordinary order-fourteen completion has the
precise adjoint frame below and must put at least two literal
singleton rows before either pair's return in the reverse
chronology. This is not a general DIRK width obstruction.

## Exact compression guard and rank ledger

Write $X=1-c$, let $B$ be the monic hull of the old pure copies, and
use the same actual rooted residual spaces $Z_m$, annihilators
$W_m=Z_m^\perp$, and lower-triangular residual action $N$ in physical
forward chronology. The
[actual rooted transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md)
works with six distinct new labels because $BP_3$ and the lower
old directions still evaluate injectively off $B$. In particular,

$$
 BP_{m-6}\subset Z_m\ (9\le m\le13),\quad
 XZ_m,NZ_m\subset Z_{m+1}\ (m\ge8),\quad
 \gamma_6\in Z_8,\ \gamma_7\in Z_9 .
$$

The first two lower old residuals $D(F_7+cF_7)$ of degree at
most seven belong to $Z_8$. The true scalar quadrature pays degree
thirteen, the genuine printed sixth-correction moments pay degrees
$0,\ldots,5$, and the original padded unary tests give
$D_j=N^\top(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}$ for $0\le j\le5$.

Reverse the physical new order, including the indexing of $w,X$ and
$N$. The matrix $M=N^\top$ and its live weight conjugate
$A=\operatorname{diag}(w)^{-1}M\operatorname{diag}(w)$ are now lower
triangular. Write $V_q=e_{q_1}-e_{q_2}$ for the axis of each
two-copy numerical label $q$, in reverse chronological order, and
$\mathcal V=\mathbb RV_s+\mathbb RV_t$. Because $BP_5$ interpolates
all six numerical labels, $W_{11},W_{12},W_{13}\subseteq\mathcal V$.
In particular the reverse singleton rows satisfy the true first
three scalar primitives exactly. The first physical row must be
the first copy of a repeated label $s$, since a singleton at a
nonzero clock cannot satisfy even the first two with self alone.
At this first row $(D_1-sD_0)_{s_1}=w_{s_1}s^2/2\ne0$.
Here all new clocks, including both repeated ones, are nonzero
because zero is an old copy.

The following compression test uses the **original** physical
fold, rather than a weighted change of coordinates. Suppose a
span $L$ of one or both actual vertical axes is invariant under
$M$, is contained in $W_{11}$, and contains $D_0,D_1$.
Then $L^\perp$ is the equality space for the corresponding labelled
pairs and is invariant under the original $N$. For arbitrary
old input, the old decoder primitive has equal evaluations at
each identified pair. The actual printed corrections $k_6,k_7$
also agree there because their true residuals $\gamma_6,\gamma_7$
belong to $Z_{11}$, and their old $K_6,K_7$ polynomials agree.
Thus the full original row action preserves the pairwise
equality space through all rooted profiles, since pointwise
products preserve equality too.

Take the **earliest forward** row as each identified representative.
Aggregate donor columns onto this representative. Every
retained row is still lower triangular in forward order since
each redirected donor is no later than it was originally.
With $E$ the duplication map in forward coordinates, the induced
matrix obeys $NE=EN'$, the clocks obey $XE=EX'$, and the new
weights are $w'=E^\top w$. In particular the true reduced
$D_j'$ are $E^\top D_j$ and $D_0'=D_1'=0$. This is impossible
even with zero pools: the first live reduced **reverse** row
has nonzero clock $x$ and no earlier nonzero weights. In its
original weighted scalar equations $D'_0=0$ fixes its self
to $x$, whereupon $D'_1=w'_i x^2/2\ne0$. There is a live
reduced row because all four singleton weights survive.
No conjugation through a zero reduced weight is made.

If $\dim W_{12}=2$, take $L=\mathcal V$, invariant since
$M W_{12}\subset W_{11}\subseteq\mathcal V$. Otherwise
$\dim W_{12}=1$ by its live head component. If also $W_{11}$
is one-dimensional, it equals $W_{12}$ and is invariant
under $X$ and $M$ by the true pads. Since the two pair clocks
differ, its generator is the single first-head axis; the
same compression applies. Therefore $W_{12}=\mathbb RG$
and $W_{11}=\mathcal V$, where $G$ has nonzero first-pair
component. If $M\mathcal V\subseteq\mathcal V$, compress
both again. Hence $W_{10}$ has an axis $H$ with live pooled
projection. Because it annihilates $BP_4$, its projection
on the six distinct labels is the full one-dimensional
cofactor:

$$
 \overline H_y B(y)=\frac{\kappa}{Q_6'(y)},\qquad
 Q_6(t)=\prod_{\text{six labels }y}(t-y),\quad \kappa\ne0 .
$$

Here $\overline H_y$ means the sum of the original coordinate
values on that label. The degree-four Vandermonde has rank five;
the displayed Lagrange highest coefficients span its kernel.
Thus every pooled value is live. The actual clock pads $H,XH$
are independent modulo $\mathcal V$ and lie in $W_9$,
so $Z_9=BP_3$. The genuine printed sixth correction is
therefore given, on every original weighted coordinate, by
$S=K_6+\gamma_6$ of degree at most eight, zero at both endpoints
and orthogonal to $P_5$. Degree at most seven is excluded by
the positive $X(1-X)$ square of the remaining degree-five
factor, exactly as in the prior frame. Thus $\gamma_6$ is a
degree-eight direction independent of the two lower old
directions in $Z_8$. Comparing the true clock pads with
these exact upper dimension bounds gives

$$
 W_{11}=\mathcal V,\qquad W_{10}=\mathcal V+H P_0,\qquad
 W_9=\mathcal V+H P_1,\qquad W_8=\mathcal V+H P_2 .
$$

Choose $H$ by subtracting local axes so that $H_{s_1}=H_{t_1}=0$,
and put $h=H/w$. This uses the individual nonzero weights,
not the pools. The original scalar tests, after weighting a
reverse row by its individual weight, decompose as

$$
 w Ap(X)=wJp(X)+H K(p)(X)+V(p),\qquad p\in P_5 .
$$

Here $V(p)\in\mathcal V$, $K(t^j)=0$ for $0\le j\le2$,
$K(t^3)$ is constant, $K(t^4)$ affine, and $K(t^5)$
quadratic. The two true marks have the exact graded form

$$
 w A(X^j h)=H R_j(X)+V_j,\qquad
 V_j\in\mathcal V,\quad \deg R_j\le j+1,\quad j=0,1 .
$$

Indeed these are the transpose unary transfers of
$X^j H\in W_{10-j}$. The third mark is **not** assumed.

## Either both actual pair taps are diffuse, or just the second pair's is

For $q=s,t$ define the actual input $u_q=w_{q_1} V_q/w$.
It is one at the first copy, $-w_{q_1}/w_{q_2}$ at its
second copy, and zero elsewhere. Write $G/w$ up to scale
as $u_s+v u_t$ with $v\in\mathbb R$, and let
$H^{(q)}=w A u_q$. Then
$H^{(s)},H^{(t)}\in W_{10}$ and
$H^{(s)}+vH^{(t)}\in W_{11}=\mathcal V$.
At least one has nonzero pooled projection, by failure of
the compression. If $v\ne0$, both do and both projections
are full six-site cofactors. If $v=0$, $H^{(s)}$ is
vertical and only $H^{(t)}$ has this nonzero projection.
This includes the case $M V_s$ acquires a nonzero second
vertical: one must not assume the pure $W_{12}$ line
is invariant.

## A first return cannot precede two singleton rows

A return is the second physical reverse copy of its label.
Let $r$ denote the first returned label and $q$ the other
pair. Before this first return the only available copy
of $q$, if present, is $q_1$. The original numerical
$q$ tap at either $r$ row is then exactly the true mark
$A u_q$ there. When both marks are diffuse this can
be used for either choice of $r$; in the pure-line case
it applies when $r=s,q=t$.

First suppose no singleton has appeared. If $q$ has not
appeared either, the pooled component of $H^{(q)}$ at
$r$ would be zero, impossible. Otherwise all donors
for the two $r$ rows lie at $r,q$. The first three
original scalar primitives summed with the actual
pair weights are exactly $\overline w_r Jp(r)$ for
$p\in P_2$, even if $\overline w_r=0$, by the
vertical $D_0,D_1,D_2$. If its pool is zero these tests
kill the pooled tap at $q$, contradicting full
support of $H^{(q)}$. If its pool is nonzero the test
$(t-r)(t-q)$ gives $r=3q$. If the other pair also
returns before the first singleton, its pool must
be zero by the same quadratic hull, since
$q=3r$ is incompatible with $r=3q\ne0$.
Consequently $u_q$ is exactly the $q$ indicator on
the donors to the first singleton $x$, whether only
$q_1$ is available or the two $q$ weights are opposite.

Normalize $q=1$ and hence $r=3$, rescaling clocks and
primitive actions by this live number. At the first
return's pooled $r$ row the actual $q$ tap is
$\overline w_r r^2/[2(r-q)]$.
The true pooled $D_3$ evaluated with the cubic test
$t(t-r)(t-q)$ is
$-\overline w_r J[t(t-r)(t-q)](r)$, because the
test vanishes on all its donors. Thus the true
ratio of pooled $D_3$ to $H^{(q)}$ is
$r^3/27=1$ in these normalized units. The same
ratio must hold at the first singleton $x$.
There the genuine $q$ tap is the degree-two
cardinal primitive
$J[(t-r)(t-x)](x)/[(q-r)(q-x)]$.
The actual $D_3/w_x$ is $-J[(t-r)(t-q)(t-x)](x)$.
The difference of the latter and the $q$ tap at
$r=3,q=1$ is exactly

$$
 \frac{x^2(x-3)^3}{12(x-1)}.
$$

It cannot vanish at a distinct nonzero singleton.

Now suppose exactly one singleton $x$ appears before the
first return. The other pair's first label must already
have appeared before $x$: if not, $x$ only sees the first
head and self. Its $G/w$ mark would force the head tap
zero, contradictory to the true first two primitives.
Thus its available numerical donors are $r,q,x$ and
so are those of the pooled returned row. If
$\overline w_r=0$, the three original pooled scalar
equations kill every numerical donor tap; the $q$ tap
is a full cofactor value and cannot vanish. If
$\overline w_r\ne0$, the two true $q$ taps are
multiples of $J[(t-r)(t-x)]$ at $r,x$; these are
$r^2(3x-r)/6$ and $x^2(3r-x)/6$, respectively.
Using the same cubic hull $p=(t-r)(t-q)(t-x)$
at both rows, compare their true $D_3$ to $H^{(q)}$
ratios. Clearing gives the necessary identity

$$
 Jp(r)x^2(3r-x)-Jp(x)r^2(3x-r)=0.
$$

Its exact left side is $r^2x^2(x-r)^3/4$, nonzero.
All denominators in the cardinal formulas were live
by distinctness, and the two tap ratios are justified
by actual cofactor liveness.

It remains to handle the pure-line case $v=0$ when
the first returned label is $t$. Before it the $s$
tap on every donor set is the mark $A u_s$, since
only $s_1$ occurs (or, for an earlier singleton,
there cannot be any $s$ return). That mark has zero
pooled component on each label; at any singleton
it is zero individually. With no singleton yet,
zero actual pooled $s$ tap makes the true linear
primitive force $\overline w_t=0$, because otherwise
the sole remaining donor at its own $t$ could not
satisfy both constant and linear moments. With one
singleton $x$ yet, the true degree-two singleton
test with zero $s$ tap requires $x=3t$. A nonzero
$t$ pool would similarly require $t=3x$, impossible.
Thus here too the $t$ pool must vanish. When this
pool is zero, the original pooled scalar donor
vector on the two or three available distinct labels
vanishes by the Vandermonde with the paid degrees.
But $u_t$ is one at both copies, so its pooled
$t$ tap is $\overline H^{(t)}_t=0$, again impossible.

All cases prove that at least two singleton rows occur
before the first return. In particular the first two
physical reverse rows are the two different pair
heads: if the first singleton were before the other
head, with no earlier return, its $G/w$ action again
kills its sole head tap. The proof used no deletion
or division at zero pooled weights.

## Replay

The symbolic receipt verifies the original scalar taper and
determinants, including both exact factorizations. The causal
compression, dimension guards, and weighted transfers are
proved above. Source transfer: original shared-endpoint leaf
`167e037e`; one-repeat frame on the public main at `9e1d3cba`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
