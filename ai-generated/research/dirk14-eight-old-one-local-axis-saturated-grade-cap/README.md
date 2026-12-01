# One-local true D2 excludes the saturated grade W9=W8

Use the real
[restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md),
including literal restore, individually live late weights,
one actual late occurrence at each old overlap $a,b\ne0$,
no late row at the old endpoint $1$, and true $D_0=D_1=0$.
Assume ordinary order fourteen and true $H=D_2$ nonzero
on just the overlap $a$. This packet excludes the
**saturated** case $W_9=W_8$. The actual $S=N^\top H$
may be arbitrary, including genuinely off both overlaps.
Unsaturated grades and general twenty-stage tableaux
are not excluded.

## Removing one physical axis, and the two invariances

Use the literal weighted reverse action $\widehat A$
and $h=H/w$, $s=S/w$. If all preceding nonzero clocks
are absent, $D_1=0$ at the first nonzero clock forces
self tap $X/2$, hence the true height $X^3/6\ne0$.
So that clock is the unique physical $a$ row and
$h_a\ne0$. On every row other than $a$ the actual
$a$ tap is $s/h_a$, by $\widehat A h=s$.
This includes physically zero taps before the axis.

Let $E=\mathbb RH$ be this coordinate line.
The restored theorem gives $\dim W_8=4$, and
$E\subseteq W_{11}\subseteq W_8$. The actual
grade inclusions are $XW_9,N^\top W_9\subseteq W_8$.
Thus saturation makes $W_8$ invariant under **both**
$X$ and $N^\top$. Restricting to the physical coordinates
other than $a$ has kernel $E$, so the restriction
has dimension three and is invariant under the
diagonal clock action $X$. The individual clock
cardinals are spectral projections on the different
numerical nonaxis sites; they preserve the restricted
space. Hence that space is supported at no more
than three numerical labels. This is physical support,
not a pooled or weighted-site assertion. We need
no invariance of an $N^\top$ quotient by $E$.

At a nonaxis row where all $W_8$ coordinates vanish,
the genuine scalar execution is pure through degree
five: $D_0=D_1=0$, and $D_j\in W_{13-j}\subseteq W_8$
for $2\le j\le5$. Its $a$ tap also vanishes since
$S\in W_{10}\subseteq W_8$.
We call such a row pure. There are at least five
different genuine off labels (excluding both old
overlaps), including the initial origin: otherwise
the total scalar site count including $0,1$ is at
most seven, and $X(1-X)$ times the squared hull of
the remaining sites contradicts the exact degree-13
scalar rule. These statements are independent of
all pooled weight signs.

## At most two supported proper labels

If the restricted support has at most two different
nonzero labels, consider the first proper nonaxis
clock $x$ numerically outside the support.
It is pure on $P_5$. It needs at least two
earlier nonzero nonaxis sites different from $x$:
if at most one is $u$, the polynomial
$t(t-x)(t-u)^2$ has zero taps and a nonzero oriented
primitive. It has strict sign except at isolated
zeros on the interval between $0$ and $x$; add a
dummy $u$ when no such donor exists. Its degree
four suffices for the contradiction.

Thus the first pure exit sees exactly the two
supported nonzero labels $u,v$ and origin/self.
Pure scalar $P_5$ execution on the degree-four hull
$t(t-u)(t-v)(t-x)$ and its product by $t$ gives
$u+v=x$, $uv=x^2/5$, by the two exact zero
primitive equations. There must be a second
different proper clock $y$ outside those supports
by the original off-site count. All its possible
effective donor labels are among $0,u,v,x,y$:
repeats merely split scalar weights and the axis
tap is zero. With $z=y/x$, the oriented primitive
of their degree-five hull is
$-x^6 z^3(z-1)^3/30\ne0$.
This contradicts true scalar $P_5$ at that pure
row. The calculation also appears in the
[overlap-confined S cap](../dirk14-eight-old-one-local-axis-local-s-complete-cap/README.md),
but its stronger tap hypotheses are not needed here.

## Exactly three supported proper labels

Now all three support groups are proper and each
has exactly one off line: dimension three and
distinct clock projections leave one dimension per
group. At each such clock $u$, choose a nonzero
actual vector $L_u\in W_8$ supported only there,
using the clock projection off $a$ and subtracting
the $a$ axis. Let $\zeta_i=(L_u)_i/w_i$ on that
physical group. Every scalar defect in grades
three through five is a fixed multiple of this
localized height within the group. So is $s_i$,
since $S\in W_8$. Therefore after removing the
$a$ tap the action on a polynomial $P\in P_5$ is

$$
              JP(u)+\zeta_i K_u(P),
              \qquad JP(u)=\int_0^u P(t)\,dt,
$$

where the linear map $K_u$ on polynomial inputs
is the **same** for all actual rows at $u$.
For example its contribution from the removed
axis is a fixed multiple of $-P(a)/h_a$.
No proportionality between maps at different
clock groups is required.

Choose the first *physical* proper nonaxis row
$x$ where all $W_8$ entries vanish. It exists by
the original count, since only three proper
nonaxis groups are supported. It could be a
zero-height occurrence at a supported clock,
not necessarily a new group. Before it, all
proper nonaxis rows lie at the three supported
clocks and their respective $\zeta_i$ are live.

If a proper group $u$ has acquired unequal
heights before this row, compare two such earlier
physical rows at $u$. For every polynomial in
$P_5$ vanishing on all nonaxis donor labels of
the later of the two rows, its earlier scalar
action also vanishes, by causality. Subtract the
two normalized equations displayed above.
Unequal $\zeta_i$ force $JP(u)=0$ for every such
polynomial. If the available sites were at most
origin, $u$, and one other proper label, the
same degree-four sign polynomial forbids this.
Otherwise all three supported proper labels
had already occurred. Both their degree-four
hull with origin and its product by $t$ must
therefore have zero oriented primitives at
$u$. The exact scaled equations are again

$$
     p/12-q/6-1/20=0,\qquad
     p/20-q/12-1/30=0 ,
$$

with $p,q$ the sum and product of the other
two proper labels divided respectively by
$u$ and $u^2$. They force $p=1,q=1/5$.
Both other ratios are thus
$(1\pm1/\sqrt5)/2$, strictly between zero and
one. In particular $u$ must have strictly largest
absolute value among the three labels. There can
be **at most one** nonflat proper group before
the first pure row. This conclusion does not
assume positive clocks or a numerical ordering
of the physical chronology.

At the first pure row $x$, $N^\top L_u$ vanishes
in that actual coordinate for every $u$, because
$N^\top L_u\in W_8$. Equivalently the true
$\widehat A$ action on the localized normalized
vector $L_u/w$ vanishes there. For a preceding
flat group $u\ne x$, all available heights were
the same live scalar, so this action forces its
pooled scalar tap to vanish. If a supported
group instead equals $x$, its prior and self
taps are all at the same clock $x$, and need
not be split. Only the origin, the clock $x$,
and possibly the one unequal proper group
remain effective. This contradicts pure $P_4$
at $x$ by the degree-four sign polynomial above.
This closes the saturated grade.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The exact replay checks the subtraction and
Lobatto arithmetic; the physical mode and
invariance implications are proved above.
