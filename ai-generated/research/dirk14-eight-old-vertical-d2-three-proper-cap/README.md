# Three proper physical H-support groups violate the actual P4 flag

Use the real [restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md)
with true $D_0=D_1=0$ and ordinary order fourteen.
Assume true $H=D_2$ has physical support on exactly
three different **nonzero** numerical reverse labels.
They may include either old overlap. Physical repeats
and all discrete signs are arbitrary. This packet
does not assume that the grouped sum of $H$ is zero,
nor does it address support including origin.

The [strict quotient dimensions](../dirk14-causal-clock-quotient-strict-flag/README.md)
give $W_9=HP_2$, $W_{10}=HP_1$ and $W_{11}=HP_0$
by the independent clock pads on three live groups.
In the actual weighted reverse action, with $h=H/w$,
we therefore have the real **degree-four** flag

$$
 \widehat A X^j=X^{j+1}/(j+1)+hT_j\quad(0\le j\le4),
 \qquad \widehat A h=hR_0,\quad
 \widehat A(Xh)=hR_1 .
$$

Here $T_0=T_1=0$, $T_2=1$, $T_3,R_0$ are affine,
and $T_4,R_1$ are quadratic at most.
No true degree-five scalar action or second clock
mark $X^2h$ is imposed. At any proper clock outside
support the true scalar action is pure on $P_4$ and
both actual marks vanish. Origin always has $h=0$.
The actual quadrature requires at least six distinct
proper late clocks including both overlap clocks, so
at least three proper clocks outside these supports
must eventually occur.

Until three different proper clocks are available,
a first nonflat proper repeat at $y$ is impossible:
the scalar polynomial $t(t-y)(t-u)^2$ kills all
donors with at most one other proper label $u$,
but its strict oriented primitive is nonzero.
Comparing two rows with unequal heights at $y$
would force that primitive to be zero. Also the
first three different proper clock heights are
live. Otherwise the first zero would see at most
two flat live prior proper groups. Its two true
marks kill their scalar group taps by distinct
Vandermonde, leaving origin and self, which cannot
pay the first two scalar powers. This argument also
shows that all three live groups occur before any
first distinct proper clock outside support.

## A two-dimensional pure P4 determinant

For any $w\ne0$ let

$$
 V_w=\{P\in P_4:P(0)=P(w)=JP(w)=0\},\qquad
 JP(x)=\int_0^x P(t)\,dt .
$$

After the nonzero real scaling $t=w u$,
$V_w$ is the two-dimensional space spanned by
$p=u(u-1)(u-1/2)$ and
$q=u(u-1)(u^2-u+1/5)$.
Both vanish at origin and endpoint and have zero
primitive at the endpoint. The two polynomial
zeros leave $u(u-1)P_2$ and the primitive is one
nontrivial linear constraint there, so these
independent vectors span.
For the normalized primitives the exact determinant is

$$
                  q(x)Jp(x)-p(x)Jq(x)=x^4(x-1)^4/20 .
$$

Thus for **any** independent $P,Q$ in $V_w$ the
associated determinant $Q(x)JP(x)-P(x)JQ(x)$
is nonzero except at the two labels $0,w$,
regardless of the sign of $w$ (scaling the primitive
only contributes a nonzero factor).

## A nonflat repeat before the first distinct pure proper clock

Suppose after the three live proper groups
and before a new pure numerical clock there
is a first nonflat same-label repeat at $y$.
Let $C=t\prod_{u\in\text{support}}(t-u)$ and let
$L\in P_3$ interpolate the original $h$ values
on origin and the three different proper groups.
The original scalar action on $C$ at both $y$
rows is zero on all donors. Comparing unequal
heights at the same clock forces $JC(y)=0$.
Then $JC$ has a double root at $y$ since
$(JC)'(y)=C(y)=0$, and also a double root at
origin. A further different proper label with
$JC=0$ would provide two more roots counting
multiplicity, impossible since degree is five.
Thus no other old group becomes nonflat while
waiting for a different pure clock.

The true marked difference $\widehat A((X-y)h)
=h(R_1-yR_0)$ is represented on all old donors
by $\Omega=(t-y)L$, including at the new
same-group self with arbitrary height.
Comparing the two rows at $y$ forces
$J\Omega(y)=0$. The polynomials $\Omega,C$
are independent in $V_y$: both vanish at
$0,y$, and at any other support label $u$,
$\Omega(u)=(u-y)h_u\ne0$ but $C(u)=0$.
At a first distinct pure proper clock $x$
outside the three support groups, the same true
combined mark (which vanishes) is represented by

$$
             \Omega-\Omega(x)C/C(x) .
$$

It matches all old donors, kills all unequal
$y$ copies, and is zero at the new pure self.
It has degree at most four and actual pure
execution there. The required primitive is
zero, contradicting the $V_y$ determinant
since $x\ne0,y$ and $C(x)\ne0$ by separation.

## No nonflat repeat before the first distinct pure clock

Otherwise let $w$ be the first distinct proper
clock outside support. The earlier proper
heights are all flat and live. Let $L_0,L_1\in P_4$
be the genuine polynomial representatives of
$h,Xh$ on the old four distinct donor labels
and the new pure self $w$. Both vanish at
$0,w$; their pure primitives vanish at $w$
by the two actual zero marks, so both belong
to $V_w$. They are independent because at
three distinct live proper groups $u$ one has
$L_1(u)=uL_0(u)$.

Before the next distinct pure proper clock,
a first nonflat waiting repeat at an old
proper $y$ would keep the actual combined
input $(X-y)h$ represented by $L_1-yL_0$:
all earlier groups are still flat and the
changed self is killed. This is degree at
most four. Comparing two $y$ rows forces
$J(L_1-yL_0)(y)=0$. But since
$L_1(y)=yL_0(y)$ and $L_0(y)$ is live,
this contradicts the $V_w$ determinant at
$y\notin\{0,w\}$. No group other than the
three proper supports can have nonzero
height, so all waiting repeats stay flat.

There must be a next different pure proper
clock $x$ outside support by the original
site count. The input
$L_1(x)L_0-L_0(x)L_1$ is degree at most four,
matches a fixed linear combination of the
two actual marks at every old donor, and is
zero at the new self. Its genuine pure
primitive must vanish, in contradiction to
the same $V_w$ determinant. This covers all
proper-only three-support placements.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The arithmetic verifies the universal
two-profile primitive determinant used in
both distinct chronological cases.
