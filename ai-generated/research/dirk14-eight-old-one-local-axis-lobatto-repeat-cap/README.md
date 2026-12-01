# The nonflat one-local-S Lobatto endpoint cannot gain a new clock

This is a scoped obstruction for the **positive**
[nonflat Lobatto repeat prefix](../dirk14-eight-old-one-local-axis-lobatto-repeat-prefix/README.md),
not a denial that its six physical rows and signed scalar
attachment exist. It excludes the first separated proper
clock in that balanced prefix, even after any number of
additional waiting repeats at the same labels. It is not
an exclusion of other genuine off $S$ or higher-rank
architectures.

Keep the actual restored $8+12$ flag and one-local $H=D_2$
at $a$, with $S=N^\top H$ of physical support on at least
four different numerical labels off the $a$ axis, so the
true $W_8,W_9,W_{10}$ are as in the positive packet.
There is exactly one physical row at $a$. Assume the
first three different proper clocks besides $a$ are the
two Lobatto interiors and their endpoint $y\ne0$, in
that chronological order, their true normalized $s=S/w$
heights having the balanced shape of that packet.
Then any repetitions up to the first new separated clock
are covered. The later rows' clocks or weights are not
otherwise prescribed.

Normalize the endpoint to $1$ (by nonzero real
scaling); the distinguished axis $a$ is now another
nonzero clock. In this normalization the off donors
are $0,u,v,1$, with $u+v=1$, $uv=1/5$,
$u\ne v$. Keep the actual scalar execution
$JP+s K(P)$ on the **nonaxis** taps through
degree five: $JP(x)=\int_0^x P(t)\,dt$ and
$K(P)=\sum_{j=3}^5 [t^j]P\,T_j-P(a)/h_a$.
The subtracted axis tap is exactly $s/h_a$,
because $H$ is localized there. Its contributions
to the two marked reads use the true $s_a$ and
$a s_a$. The scalar map $K$ has degree at most
one on $P_4$ and two on $P_5$.

## Balanced old identities and the remaining repeat freedom

Let

$$
 C=t(t-1)(t^2-t+\tfrac15),\qquad
 L=\mu t(10t^2-12t+3),\quad \mu\ne0.
$$

$L$ interpolates the actual original $s$ heights
on the four off donors; it is not meant to represent
the distinct new $s$ on a returned endpoint.
The actual first mark and scalar hull on the old
rows give

$$
 JL+LF=kC,\qquad JC+LQ=CR,\qquad
 F=(t-1)/2,\ k=15\mu/2,\quad
 Q=-(t-1)/(50\mu),\ R=t/5-3/10 .
$$

Here $F=K(L)+s_a/h_a-R_0$ and $Q=K(C)$.
Both are affine and the formulas follow uniquely
from their true values at the two live interiors.
At endpoint $1$, $JC,J(tC),JL,J(tL)$ all vanish.
This is the reason an unequal $s$ on that endpoint
can still have the true scalar/marked equations:
use the old scalar donors and zero self, as actually
constructed in the positive packet.

While no new label has entered, every repeat
at any other old label $x\ne1$ must be flat in $s$.
Indeed the actual nonaxis donors still all kill $C$,
so $JC(x)+s Q(x)=0$ both at the previous row and
at the repeat. Since $Q(x)\ne0$, they have equal
$s$. This also proves zero height at all waiting
origin returns. Every waiting repeat at $1$ may
have an unknown distinct height; the proof below
kills all of them with the **same** factor $X-1$.
There is no assumption that a waiting endpoint
copy must be flat, have zero self, or share a
particular split.

Write $b_0=J(tL)-tJL$. In the actual second marked
read minus $X$ times the first, off donors see
$(t-X)L$ and the distinguished-axis contribution
is $(a-X)s_a/h_a$. Its linear coefficient $B$
has degree at most two and is exactly

$$
       b_0+LB=CM,\qquad
       B=(t-1)(5t-2)/10,\quad M=3\mu(3t-2)/2.
$$

Indeed the true older marks bind $B$ at the three
distinct live proper sites, and the displayed
identity verifies those values. Likewise the
degree-two actual scalar coefficient
$K_1=K(tC)-tK(C)$ is fixed by the true scalar
reads on the same three sites. With
$K_0=J(tC)-tJC$, the identities are

$$
 \begin{aligned}
     K_0+L K_1 &= C D,\\
     K_1&=-(t-1)(2t-1)/(150\mu),\\
     D&=-(t^2+3t-3)/30 .
 \end{aligned}
$$

At an old proper site the scalar input $(t-X)C$
is zero on all its nonaxis donors, so the displayed
three values fix the actual $K_1$ without a new
coefficient choice.

## The first new literal row

At a separated clock $x$, with genuine height $s$,
set $\theta=(s-L(x))/C(x)$; the denominator is
nonzero by separation from the four actual labels.
The true degree-five scalar $(t-x)C$ input is zero
on every nonaxis donor, even if several repeat.
Thus it requires $D+\theta K_1=0$ at $x$.

Use the physical marked difference
$\widehat A((X-1)s)=s(R_1-R_0)$.
The actual nonaxis input is the degree-four polynomial
$(t-1)L+(x-1)\theta C$: it is unchanged at the old
nonendpoint donors, vanishes at every endpoint copy,
and is exactly $(x-1)s$ at the candidate self.
Add the true distinguished-axis tap on
$(a-1)s_a$ separately. The scalar execution minus
the required mark, divided by the already live
$C(x)$, is exactly

$$
 M+\theta B+(x-1)\bigl(k+\theta(F+R)+\theta^2 Q\bigr).
$$

For example this decomposition follows by adding
$x-1$ times the first-mark algebraic expression
to the second-minus-$x$ first, with the candidate
profile $L+\theta C$. Neither of those two separate
marks is imposed after a nonflat endpoint; only this
combination represents the genuine input, since it
has zero value at every endpoint copy.

Write the last quadratic as
$g_0+g_1\theta+g_2\theta^2$ at the candidate.
The true scalar relation yields the necessary
cleared expression

$$
 g_0 K_1^2-g_1 D K_1+g_2 D^2
                 =-\frac{x^2(x-1)^4}{1800\mu}.
$$

No division by $K_1$ is used; in particular the
possible polar $x=1/2$ does not escape.
The expression is nonzero at every separated clock.
The restored original quadrature requires at least
five different off labels besides the old overlap
sites, so a full completion cannot stay forever
on the four existing nonaxis labels.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The arithmetic certificate is self-contained
and the independent literal positive replay
is pinned as a prerequisite.
