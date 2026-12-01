# One-local-overlap D2: exact Simpson obstruction for the early cascade

Use the real
[restored regular eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md)
and its true annihilator grades. Keep distinct old
overlap sites $a,b\ne0$, each occurring exactly
once among the actual late rows, and no late $X=1$.
All late weights are individually live,
$D_0=D_1=0$, and ordinary order fourteen is assumed.
Let true $H=D_2$ be nonzero on just the overlap $a$,
and suppose its actual transpose $S=N^\top H$ is
supported at the two overlap coordinates.
Set $G=N^\top S$ and let $E$ be the span of
the two actual overlap axes.

This packet proves the necessary cascade shape
$W_9=E+\mathbb R G$, $W_{10}=E$ is impossible.
In particular $G$ cannot have physical off
support on three or more distinct numerical
groups under the stated premises, even if each
grouped sum is zero. The low-group cases with
different grades are not claimed by this packet.

## The first two nonzero physical clocks and the tap identities

In reversed chronology, take $\widehat A_{ij}
=w_jN_{ji}/w_i$ with indices already reversed;
write $h=H/w$, $s=S/w$, $g=G/w$.
Thus the literal marked equations are
$\widehat A h=s$, $\widehat A s=g$.
All prior donors before the first nonzero clock
are zero. There true $D_1=0$ makes the self tap
$X/2$, giving actual height $h=X^3/6\ne0$.
So that clock must be the unique $a$ row.

At the first nonzero clock other than $a$,
the true scalar reads through degree two are pure,
since only $H_a$ is live. If $s=0$ there,
$\widehat A h=s$ forces the $a$ tap zero.
Origin and self alone cannot integrate the first
and second powers at a nonzero clock. Hence this
row is the unique $b$ overlap, and $s_b\ne0$.
This is proved, not an extra hypothesis.
It follows that $H,S$ span $E\subseteq W_{10}$
from the actual grades $H\in W_{11}$,
$S\in W_{10}$. On **every** off row the tap to
$a$ is zero and the actual tap to $b$ is exactly
$g_i/s_b$; this includes pre-overlap zero taps.

There are at least five different numerical off
sites: otherwise the total distinct original
scalar sites would be at most seven, including
$0,1$. The polynomial $X(1-X)$ times the squared
hull of all other sites then has degree at most
twelve and positive integral, contradicting the
true degree-13 scalar rule. No pooled weight
sign or nonvanishing is used.
In particular a first proper off row exists.
At that row, the donors are among $0,a,b,v$,
with $a$ tap zero, so its actual $b$ tap and
$g$ are nonzero by the pure first two powers.

## One true scalar contact, then an exact collision

Assume $W_9=E+\mathbb RG$, $W_{10}=E$.
True $D_3\in W_{10}$ means scalar execution on
all off rows is pure on $P_3$. This also uses
$D_0=D_1=0$ and $H$ supported at $a$.
Since $D_4\in W_9$, its off normalized defect
is $\lambda g$ for one scalar $\lambda$.

The first proper off row at $v$ uses only
$0,b,v$ as scalar donors, even with any prior
zero repeats. True execution of their cubic hull is
zero, and its oriented primitive is

$$
      \int_0^v t(t-b)(t-v)\,dt =v^3(2b-v)/12 .
$$

Thus $v=2b$; this is valid for either sign of $b$.
If $2b$ is a previously forbidden clock the
contradiction is already obtained. Otherwise
the exact Simpson taps on $0,b,2b$ are
$(b/3,4b/3,b/3)$. Its genuine fourth scalar
defect is $4b^5/15$, so $\lambda s_b=b^4/5$,
using the live tap $4b/3$.
Consequently the fourth scalar defect at every
off row is $(b^4/5)$ times its actual $b$ tap.

Choose the first distinct subsequent proper off clock
$x\notin\{0,v\}$, which must exist by the off-label
count. All preceding proper off clocks were $v$,
so the $P_3$ execution uniquely gives the pooled
cardinal taps on $0,b,v,x$; $a$ still has zero tap.
There is exactly one actual $b$ coordinate.
Normalize $y=x/b$. Its cardinal tap there divided
by $b$ is $-y^3(y-4)/(12(y-1))$.
The true fourth scalar condition on the vanishing hull
$t(t-b)(t-2b)(t-x)$ gives, after dividing by $b^5$,

$$
     \int_0^y t(t-1)(t-2)(t-y)\,dt
         -\frac{y^3(y-4)}{60(y-1)}
     =-\frac{y^3(y-2)^3}{20(y-1)} .
$$

It must equal zero, but $y\ne0,1,2$ by actual
clock separation and the definition of off.
This excludes the grade shape independent of
any repeated physical donors at $0,v$.

Finally, if $G$ has three or more different
off support clocks, $G,XG$ are independent modulo
$E$, so $W_8=E+\operatorname{span}(G,XG)$ by the
restored rank. If $W_9=W_8$, padding would put
$X^2G$ in $W_8$, impossible at three support clocks.
Thus $W_9=E+\mathbb RG$. If $W_{10}$ contained
$G$ modulo $E$, $XG$ would have to belong to $W_9$,
impossible at two or more support clocks.
So the exact grade shape already excluded follows.

## Replay

Run python3 -B replay.py with SymPy and compare
expected.txt; run sha256sum -c SHA256SUMS.
The symbolic arithmetic verifies the signs and
true fourth-order residual without assuming
positive weights or clocks.
