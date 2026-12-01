# Single true H support with exactly two exterior S groups cannot complete

Keep the real
[restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md),
including true $D_0=D_1=0$ and ordinary order
fourteen. Suppose $H=D_2$ has physical support
at only one numerical clock $y$, and actual
$S=N^\top H$ has physical support at exactly
two different numerical groups **outside** $y$.
Repeated $y$ rows do not count as exterior groups.
Both possibilities for $S|_y$ are handled:
proportional to $H|_y$ below, and
[nonproportional here](NONPROPORTIONAL.md).
Neither sign nor nonvanishing of pooled discrete
weights is assumed. More exterior S groups remain
separate, and this is not a general width result.

## Exact common ingress

Write $h=H/w$, $s=S/w$ and use the actual
weighted reverse matrix $\widehat A$; in
particular $\widehat A h=s$ is a real read.
The first nonzero proper clock must be $y$:
with only origin and its self, true $D_1,D_2$
give $h=y^3/6\ne0$.
Normalize $y=1$, so early $h_y=1/6$,
$s_y=1/12$ on all copies before any
different proper clock. Let $u$ be the
first different proper clock.
Its true P2 pure action on $0,1,u$ fixes
$s_u=u^3/[36(u-1)]\ne0$.
By the [strict quotient dimensions](../dirk14-causal-clock-quotient-strict-flag/README.md),
$W_{10}=\operatorname{span}(H,S)$ and the
true normalized $D_3$ is $\alpha h+\beta s$,
$\beta=3(u-2)(u-1)$ as read at $u$.
Also $W_9=H+SP_1$ (notation for the span),
because the two exterior groups distinguish
the two pads $S,XS$ modulo $H$.

Until the next distinct proper clock after
$y,u$, all scalar donor labels are among
$0,y,u$. If $h$ at $y$ stays flat, true
P2 action fixes every pooled $y$ tap and
therefore all $s$ values at each of these
labels, including $s=0$ at origin.
At any first nonflat $h$ at $y$ in this
timing, $\beta\ne0$: otherwise $u=2$,
and comparing the two true scalar
$C_3=t(t-y)(t-u)$ reads at the uneven $y$
rows would force $JC_3(y)=0$, which instead
requires $u=1/2$. For $\beta\ne0$ this
same hull gives the actual affine relation
$s=\tau h+\nu$ on **all** available $y$
rows, with the constant
$\nu=-JC_3(1)/\beta$.
It also fixes $s$ at $u$ and gives $s=0$
at every waiting origin.
If $\nu=0$, $s$ is proportional to $h$
on the two specifically compared rows.
Then their actual defects through degree
four are proportional to $h$ with common
coefficients, since $D_4\in W_9=H+SP_1$.
Comparing the true $C_3,tC_3$ scalar
actions forces both their primitives
zero at $y$. But $JC_3(y)=0$ requires
$y=2u$, and then $J(tC_3)(y)=-4u^5/15$.
Consequently any such early nonflat pair
has $\nu\ne0$. In particular it is
impossible if the global $S|_y$ is
proportional to $H|_y$.

The next distinct proper clock $v$ after
$y,u$ must have live $s$. If all the prior
$h$ at $y$ were flat and $s_v=0$, then
$\widehat A h=0$ kills the pooled $y$ tap.
The true $\widehat A s=0$ there (by $W_9$)
kills the other live flat $u$ group, leaving
only origin/self for the contradictory P2.
If there were an early nonflat $h$, the case
must be nonproportional and
$W_8=H+SP_2$: on the two exterior labels
and the distinct component at $y$ its four
vectors are independent. Set $s^\*=s-\tau h$.
It is still flat at $y,u$ with live values
$\nu,s_u$, and zero at origin. If new $v$ had
$s_v=0$, the two actual marks
$\widehat A s^\*$ and $\widehat A(Xs^\*)$
would both vanish by $W_9,W_8$.
They kill both flat effective group taps,
again impossible. Thus $v$ is the second
live exterior support group and it is
proper: an exterior origin cannot count
as that second numerical group.
There are later distinct pure proper
labels outside $y,u,v$ by the original
requirement of at least six different
nonzero proper late labels.

When $h$ is flat up to $v$, its pooled $y$ tap
is $6s$ at every row. For the actual
off-$y$ cubic $C=t(t-u)(t-v)$, the scalar
coefficient after moving that tap is

$$
          \beta-6(1-u)(1-v)=3(u-1)(u-2v).
$$

It is live: at $v$ a zero coefficient
would require $v=u/2$ but
$JC(v)=v^3(2u-v)/12\ne0$.
Consequently $s_v=v^3(2u-v)/[36(u-1)(2v-u)]$.
All waiting $s$ at $u,v,y$ stay
flat while $h$ stays flat and before any
new label: on each fixed label the true
cubic action is affine in the unchanged
$h$ and in $s$ with that same live
coefficient. This includes $s_y=1/12$
at every such $y$ copy.

## Proportional case: two true pure-contact gates

Assume globally $s|_y=\tau h|_y$.
Then $\tau=1/2$ in these units and
$s^\*=s-\tau h$ is identically zero
on the $y$ group.
The space $W_9=H+SP_1$ is supported
at $y,u,v$, with one line in each
group. In particular actual scalar
defects through four and both
$\widehat A h,\widehat A s^\*$ vanish
at all other proper clocks.
At a $y$ row those scalar defects
and the second mark are proportional
to the physical $h$ with fixed
same-clock coefficients.

We use the exact
[two-support pure calculation](../dirk14-eight-old-one-local-axis-small-support-cap/README.md)
as an arithmetic lemma. In that proof
take unit $u$ (not the H-clock) and
divide the effective marker by $s_u$
to normalize it to $1$ at the first
exterior support. Its other height is
$r^3(2-r)/(2r-1)$ for $r=v/u$,
as earned in the ingress while $h$
was flat. The two true primitive zeros
of the scalar hull and of that marker
force $r=(7\pm2\sqrt6)/5$ and the
first pure reference $w/u=5(r+1)/6$.
Its true multiplied marker primitive
is live, the two waiting hull primitives
at $u,v$ are live, and an exact D5
correction of this multiplied marker
has the second pure gcd with collision
roots only, in both real embeddings.

### Nonflat h at y after u,v but before a new pure label

No such nonflat $h$ could occur before
$v$ in the proportional branch, by
the actual Simpson comparison in the
common ingress. Suppose it does occur
at $y$ after $u,v$ and before the
first different pure proper outside
$y,u,v$. The two exterior heights
are still flat by the earned cubic
pivot until this first H change.
Let $C_4=t(t-u)(t-v)(t-y)$, and
let $L$ be the degree-three interpolation
of the actual $s^\*$ at those four
labels (zero at $0,y$).
At the original unequal $y$ rows,
the true scalar $P_4$ action on $C_4$
and the actual $s^\*$ mark (represented
by $L$) have defect terms proportional
to $h$. Comparing those rows gives
$JC_4(y)=JL(y)=0$.
This is the two-support pure-contact
calculation with the **reference
label $y$**, but it was earned by
subtracting unequal physical $y$ rows:
neither row was treated as pure.

At that contact, the actual
$\widehat A(Xs^\*)$ is represented by
$tL$ (degree four), so its constant
term when comparing the $y$ heights
is the genuine $J(tL)(y)\ne0$.
Hence its true vector $Z=N^\top X(S-\tau H)$
is outside $W_9$, since there every
normalized value at $y$ is proportional
to $h$. It belongs to $W_8$ by grade,
so $D_5-\lambda Z\in W_9$.
Now compare the two original degree-five
$tC_4$ equations at the unequal rows:
all taps are zero on this scalar hull,
so $J(tC_4)(y)+\lambda J(tL)(y)=0$.
This fixes exactly the two-support
$\lambda$ in the chosen units.
At later rows outside $y,u,v$, the
true degree-five scalar defect is
$\lambda\widehat A(Xs^\*)$ and the
$s^\*$ mark is zero.
While waiting, any change at $u,v$
in $s^\*$ would force $JC_4$ there
to vanish by the actual $P_4$ action
and fixed same-clock coefficients.
Both primitives are live by the
two-support replay, so these heights
stay flat. The $y$ variants do not
affect $s^\*$ (identically zero there).
The next different pure label
therefore has exactly the old two-support
second-pure input polynomials, including
its genuine $D_5$ correction.
The exact collision gcd excludes it.

### Flat h through the first different pure clock w

At the first proper $w$ outside $y,u,v$,
the zero $h$ mark kills the pooled $y$
tap since $h$ was flat and live there.
The actual scalar action is pure on $P_4$
over $0,u,v,w$, and the $s^\*$ marker
vanishes. Thus the same earned Q(√6)
pure reference and its live multiplied
marker apply at this row. That mark
spans $W_8/W_9$, and the actual scalar
$D_5$ defect fixes its coefficient
from the previous arithmetic.

Set $C_4=t(t-u)(t-v)(t-w)$ and let $L$
interpolate $s^\*$ on these four
effective donor labels.
Both are independent elements of
the [two-profile space $V_w$](../dirk14-eight-old-vertical-d2-three-proper-cap/README.md):
$JL(w)=JC_4(w)=0$ by the true first
pure conditions. Before the next
different proper clock, any first
$h$-nonflat waiting row at $y$ sees
the same actual $s^\*$ profile
$L-L(y)C_4/C_4(y)$ as its earlier
$y$ row. This polynomial is degree
four and also zero at $y$, so it is
valid even at the new self.
The true $P_4$ scalar and $s^\*$
action there have the same linear
coefficients in the $y$ height, so
comparison forces its pure primitive
to vanish. This contradicts the
nonzero $V_w$ determinant at $y$.
For a first change in $s$ at $u$ or
$v$ while $h_y$ stays flat, the
effective hull $C_4$ can see only the
pooled $y$ tap, proportional to $s$
by $\widehat A h=s$ and flat $h_y$.
The genuine scalar $P_4$ read on the
same input is $JC_4+sK(C_4)$ at that
group. Comparing changed $s$ forces
the corresponding nonzero primitive
$JC_4(u)$ or $JC_4(v)$ to be zero.
Thus no waiting change occurs,
including arbitrary physical repeats.
The next pure clock again has killed
$y$ tap, identical true input
polynomials and degree-five relation,
contradicting the second pure gcd.

## Replay and scope

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The exact pure arithmetic and universal
two-profile determinant are independently
pinned. Together with the [nonproportional case](NONPROPORTIONAL.md)
this closes exactly two exterior S groups,
not three or more.
