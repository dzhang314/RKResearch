# The unbalanced quartic live line is impossible at real width fourteen

Here $f_4=4$, $\operatorname{rank} BF_4=1$ on an actual strict
order-ten fourteen-stage real method. Write $C=\operatorname{diag}(c)$,
$Y=I-C$, $B=\operatorname{diag}(b)$, $h=2bYA-bY^2$. Assume
that the clock-pooled $h$ masses are not all zero. This leaf does
not require the original quadratic dirty support to be one clock.

## Exact pure ghost mask and the effective reverse bank

Use the [true equality ranks](../ERK10-FOURTEEN-STAGE-EQUALITY.md).
The outgoing Hermite gain forbids invariant $F_4$ (it would force
$f_5\ge6$), so $F_5=F_4+CF_4$. Its physical terminal coordinate
vanishes because that of $F_4$ does; the literal model $30b_{14}H$
therefore gives $b_{14}=1/30$, with
$H=X(42X^4-84X^3+56X^2-14X+1)$. In particular $e_{14}-H(c)\in F_5$.

Nonzero pools and eight paid $h$ moments give at least nine active
clock labels. By [actual spectral rigidity](../erk10-full-row-clock-rigidity/README.md),
$V_3=\operatorname{Ann}(E_5)=h\mathcal P_2$ has no clock eigenline.
Choose $x\in F_4$ with $Bx\ne0$, then $Bx=hP_2(c)$ with
$P_2\ne0$. Since this live line is not a clock eigenline, $BF_5$
has rank two. Thus the ghost kernel of $F_4$ and of $F_5$ is the
**same** three-dimensional $K$, with $CK\subset K$ and
$F_5=K+\langle x,Cx\rangle$. Consequently
\[
                 H(c_i)=T(c_i)x_i
             \quad(i\ne 14\text{ true live}),\quad \deg T\le1.     \tag{1}
\]
Two live same-clock rows cannot have identical $x$ readings,
or their difference would give a forbidden clock eigenrow in $V_3$.
In particular a live fibre has at most two coordinates.

Let $z$ be the number of zero ordinary weights and $g$ the number
of labels with at least one individual active ghost $h_i\ne0$.
$g\le2$ because those labels root $P_2$. Each such ghost mask
has nonzero $h$ reading; since $K$ is invariant, its vectors
must be killed by each of these disjoint ghost-only covectors.
Therefore $3\le z-g$. This argument uses individual nonzero
ghost pivots even if a ghost-only mass pool vanishes.

Reverse the true physical order and choose nonzero $\Delta_i$:
$b_i$ on lives, $h_i$ at active ghosts, and 1 at dormant ghosts.
The actual normalized strict transpose has the six
[masked linear tests](../erk10-two-zero-masked-unbalanced/README.md#a-strict-masked-13-row-bank-not-division-by-zero)
for $\ell=b/\Delta,\ u=h/(2\Delta),\ y=1-c$.
A dormant ghost is zero in *all six* inputs, and all their
prescribed outputs there are zero. Delete it in this linear bank.
At same-clock active ghosts $\ell=0,u=1/2$, so all test inputs
coincide. Keep their latest physical representative and reroute
every removed copy's taps to it. This points no later in reverse
and preserves strictness and all tests on retained sites.
All actual live sites, including 14 and the true 13, remain.
This does not delete any forward rooted row.

The first four nonterminal effective reverse sites cannot all be
active at distinct labels. Apply the genuine masked four-site
local lock to the retained bank: the first three calibrated
rows must have $\ell\ne0$, since $y\ne0$ and
$u=\kappa y^j\ell\ne0$, $j=1$ or 2. The earliest discarded
active ghost before that cut would have an even earlier retained
ghost representative; impossible. Every discarded dormant
is zero in $y(u-\kappa y^j\ell)$. Thus propagation uses the
unmodified strict bank and actual $h,b$ moments
(cf. [rank-zero chronology](../erk10-quartic-rank-zero-lobatto-exit/README.md#silent-ghosts-actual-reverse-representatives-and-the-last-four)).
In particular the actual effective count $13-z+g$ for
nonterminal sites bounds the number $q$ of active distinct
labels by $12-z+g$. Combining
$9\le q\le 12-z+g\le9$ gives
$q=9$, $g=z-3$, and exactly ten effective nonterminal slots.
The rank of the pool covectors on ghosts is precisely $g$,
so $K$ is their entire common ghost kernel.

## A genuine corrected quartic with only one old possible mismatch

All nine $h$ pools $\omega_\lambda$ are nonzero because the
eight zero moments and a nonzero pooled vector yield the exact
barycentric line. The four actual tests $hC^j x=0$ for
$j=0,\dots,3$ (grades at most seven) show the pooled
$hx$ means form the evaluations of a polynomial $R$ of
degree at most four. Indeed interpolate the ratio by the
nonzero barycentric row to degree eight, then remove the
highest four coefficients in order by the four tests.
At the $9-g\ge7$ active labels with no active ghost, (1)
implies $H(\lambda)=T(\lambda)R(\lambda)$. Thus $H=TR$
polynomially; $T$ is truly affine, its root $r$ is simple
in $H$, and $R$ has degree four with distinct simple roots
and $R(r)R(1)\ne0$.

On each true old live away from $r$, $x_i=R(c_i)$. At every
ghost group where the needed correction $R(c)-x$ has zero
$h_G$ pool it can be cleared by $K$. Otherwise subtract
an element of $K$ leaving its whole pool solely at the
retained latest physical active ghost, using its individual
nonzero $h_i$ as pivot. The latter phenomenon can only occur
at $r$, since the full pooled $h(R(c)-x)$ is zero at every
label and the live mismatch occurs only there. This clears
all $h$-silent ghost entries individually too. Hence
$v=R(c)-x-k$, $k\in K$, is an actual grade-four input
of model $R$, is nonzero at 14, and has possible old support
only on retained coordinates at $r$. Some old support must
survive, else the true $e_{14}$ would be in $E_4$.

Ten effective nonterminal positions at nine active labels
mean exactly **one** loss. If there is one dormant live,
it is the only loss, and all active positions have distinct
labels. At each active non-ghost label its singleton live
$x$ equals $R$, and at active ghost singletons there is no
active live peer, so any ghost residual can be cleared.
Only the dormant live can supply the needed old $v$.
Its own $h=0$ prevents inducing a residual ghost pool.
If all are active there is exactly one double, which must
be at $r$. Both its readings mismatch: for two active
lives they have distinct $x$, nonzero $h$ and mean $R(r)$;
for mixed live/ghost, $P_2(r)=0$ and live $x=0$, so its
mismatch $R(r)\ne0$ induces a nonzero ghost pool of the
opposite $h$-weighted value. We do not divide by the
ghost-only $h$ pool. These are all possibilities because
only one active ghost representative per label is retained.

## Six actual earlier labels and an impossible primitive

The unique dormant slot, or both effective occupants of the
double, must lie in the last four effective nonterminal slots,
or those four would be distinct and active. Every possible
nonzero old $v$ is therefore there. Strictness makes its
real advance $Av$ zero at at least the first six effective
old slots. They lie at six distinct active singleton labels.
Every actual active ghost copy of an earlier ghost label
is also at or before its representative, so its $Av$ read
is zero, without identifying its unweighted profile with
that representative.

The genuine grade-five model yields
$Av=(JR)(c)+k'+(a+dC)x$, $k'\in K$.
At an earlier true live this gives
$JR+(a+dX)R=0$ at its clock. At an earlier ghost label
all actual active coordinates there are ghosts, their $Av$
reads are zero, the fibre $h k'$ pool is zero, and the
true nonzero pool $\omega_\lambda$ converts the $hx$ mean
to $R(\lambda)$, giving exactly the same identity.
The polynomial has degree at most five and six roots,
so vanishes identically. Differentiating at any two simple
roots of $R$ forces $a+dX=0$ at both, hence identically.
But then $JR\equiv0$ contradicts $(JR)'=R\ne0$.
This closes the unbalanced live line. The balanced
live line and rank zero are independent leaves.
