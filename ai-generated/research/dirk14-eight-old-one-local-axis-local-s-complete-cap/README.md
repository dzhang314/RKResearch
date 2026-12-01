# Complete overlap-confined cascade cap for one-local true D2

In the real [restored regular eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md),
suppose true $D_0=D_1=0$, true $H=D_2$ is nonzero at
only one old overlap coordinate $a$, and its actual
transpose $S=N^\top H$ is supported on the two
actual overlap coordinates $a,b$. All other
restored-frame premises, including individually
live late weights, are unchanged. No ordinary
order-fourteen completion exists. Neither a
genuine off component of $S$ nor a different
old/literal restore is excluded here.

The [Simpson packet](../dirk14-eight-old-one-local-axis-simpson-cap/README.md)
derives the true first two nonzero reverse clocks
$a,b$, nonzero normalized $h_a,s_b$, and the
following actual tap identities. On any off row
the $a$ tap is zero and the $b$ tap is $g/s_b$,
where $g=G/w$, $G=N^\top S$. In particular at the
first proper off clock $g\ne0$ by true $D_1,D_2$,
since origin and self cannot pay both scalar
powers. The two overlap axes $E$ satisfy
$E\subseteq W_{10}$, $G\in W_9$ with a nonzero
physical off part, and the actual $W_8$ has
dimension four. There are at least five distinct
off numerical labels by the original continuous
square test in that packet. These facts concern
physical chronology even if a clock repeats or
a pooled weight vanishes.

## Grade nine of dimension three

Here $W_9=E+\mathbb R G$. If $W_{10}=E$,
the Simpson cap applies. Otherwise
$W_{10}=W_9$, so padding $XG\in W_9$ shows
that the off support of $G$ has only **one**
different numerical label $u$: modulo $E$,
multiplication by $X$ is scalar on its one
nonzero line. The first proper off clock is
this $u$ because $g$ there is nonzero.
Now choose the first different proper off
clock $x$; all earlier off labels are $0,u$.
At $x$, $g=0$, hence both old-overlap taps
vanish. True $D_j$ through $j=4$ vanish at
that row: $D_0,D_1=0$, $D_2$ is on $a$,
and $D_3,D_4$ belong to $W_{10},W_9$.
So the actual scalar action is pure on $P_4$
with only donors $0,u,x$. But

$$
                       t(t-x)(t-u)^2
$$

vanishes on those donors and has a nonzero
oriented primitive from $0$ to $x$.
On the open interval between the endpoints,
$t(t-x)$ has strict negative sign and the
square only vanishes at an isolated point.
Orientation reverses for negative $x$ but
the integral still cannot be zero. This case
is impossible.

## Grade nine of dimension four: both true pure exits

Here $W_9=W_8$, and clock padding preserves
this space. In the off restriction, its
kernel is exactly $E$, so its off dimension
is two. For every different off clock $u$,
the scalar cardinal polynomial of the
distinct off site set is the spectral
projection onto the physical coordinates at
$u$. Applied to multiplication by $X$ on
this invariant space, the projection
preserves the off space. Its nonzero projected
pieces at different clocks are linearly
independent. Thus all of $W_8$ is supported
off at **at most two** numerical labels.
This is a physical support statement,
not merely a statement about pooled sums.

At any off row outside those labels, $G$ and
$D_j$, $0\le j\le5$, vanish coordinatewise:
$D_0=D_1=0$, and the remaining grade is a
subspace of $W_8$. Both taps to $a,b$ are
therefore zero, and the true scalar action is
pure on $P_5$. Let $x\ne0$ be the **first**
proper off label outside the supported
groups. If it sees fewer than two distinct
nonzero prior off donors, the same
$t(t-x)(t-u)^2$ argument, adding a dummy
$u$ if necessary, contradicts even $P_4$.
Consequently the two supported groups
are different nonzero proper labels $u,v$,
both encountered before $x$. All earlier
effective donor labels at $x$ are $0,u,v$
together with its self label. Any repetitions
only split the same pooled scalar tap, while
the $a,b$ taps are physically zero.

The hull $C_4=t(t-u)(t-v)(t-x)$ and its product
$tC_4$ vanish on every allowed donor. Both
primitive integrals from $0$ to $x$ must be
zero by true scalar $P_5$. Substitute $t=xz$,
$p=(u+v)/x$, $r=uv/x^2$. After removing the
nonzero powers of $x$, the two equations are

$$
          p/12-r/6-1/20=0,\qquad
          p/20-r/12-1/30=0 .
$$

Their determinant is $1/720$ and their unique
solution is $p=1,r=1/5$. This is the original
four-donor Lobatto exit and proves
$u+v=x$, $uv=x^2/5$; it was not assumed as a
fixed site family.

At least five distinct off labels are required,
so there is a first **second different** proper
off clock $y$ outside the supports and the
first pure clock. It is again pure on $P_5$.
All its effective donor labels are among
$0,u,v,x,y$, including its own. Use the monic
degree-five hull of these labels.
After scaling by $x$ and writing $z=y/x$,
its oriented primitive is

$$
   x^6\int_0^z t(t^2-t+\tfrac15)(t-1)(t-z)\,dt
          =-x^6 z^3(z-1)^3/30 .
$$

This is nonzero because $x\ne0$ and the two
pure clocks are distinct and nonzero.
It contradicts the actual $P_5$ action.
Together with the grade-three cases this
exhausts the one-local $H$, overlap-confined
$S$ chart, with no restriction on repeated
off donor profiles or their scalar signs.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt, and check sha256sum -c SHA256SUMS.
The finite replay verifies the two pure original
hulls including signs; the prior Simpson replay
is pinned separately.
