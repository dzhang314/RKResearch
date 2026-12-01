# Single true H support with at most one exterior S group cannot complete

Keep the real [restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md)
with true $D_0=D_1=0$ and ordinary order fourteen.
Assume actual $H=D_2$ has physical support on **one**
numerical group $y$. It can consist of several physical
rows with different heights (in particular, a genuine
vertical off group). Let $S=N^\top H$. This packet
assumes that its physical support **outside** the label
$y$ is on at most one numerical group. No repeated
copy at $y$ is counted as a new exterior label.
More than one exterior S group is not excluded.

Write normalized actual weighted reverse heights
$h=H/w$, $s=S/w$. The first proper nonzero reverse
clock must be $y$, because the true first power
fixes self $y/2$ and gives $h=y^3/6\ne0$ there.
Normalize $y=1$ for the ingress; choose the first
different proper clock $u$. Before $u$, every $y$
copy has normalized height $1/6$ by true scalar
degrees zero through two on just $0,y$, and all
origins have zero height. At $u$ the scalar action
is pure on $P_2$ and determines the pooled $y$ tap,
so the actual $\widehat A h=s$ gives
$s_u=u^3/[36(u-1)]\ne0$.
Thus the exterior support is **not zero** in this
setting and its only group is this nonzero $u$.
In particular $s=0$ at **all** origins.
The original scalar site count forces further
different proper clocks after these two.

By strict [causal quotient dimensions](../dirk14-causal-clock-quotient-strict-flag/README.md),
$W_{10}=\operatorname{span}(H,S)$, and the actual
scalar third defect is $\alpha h+\beta s$, with
$\beta=3(u-2)(u-1)$ from the true $P_2$ taps at
$u$. Here $\alpha$ is an arbitrary fixed real
coefficient. This uses only these actual grades.

Until the first proper numerical clock outside
$y,u$ appears, the scalar donor hull is
$C_3=t(t-1)(t-u)$. If there is a first nonflat
$h$ at $y$ within this timing, then $\beta\ne0$:
otherwise $u=2$ and comparing the genuine zero
scalar action of $C_3$ on those two $y$ rows
would give $JC_3(1)=0$, which instead requires
$u=1/2$. For $\beta\ne0$, the actual scalar
third hull gives **all** earlier and waiting
$y$ rows the relation

$$
             s=\tau h+\nu,\qquad
             \nu=-\frac{2u-1}{36(u-2)(u-1)}
$$

with $\tau$ constant, independent of the number
of physical copies. All waiting $u$ rows have
the fixed height $s_u$ by the same scalar
hull since $h=0$ there. If there is no early
nonflat $h$, both $s$ groups are still flat:
with the first height fixed, the unique
pooled $P_2$ actions on $0,y,u$ fix the $y$
tap at each such row and hence $\widehat A h$.

## The y-component of S is not proportional to H

If $S|_y$ is not proportional to $H|_y$ on
the full physical group, the actual vector
$(X-u)S$ is supported only at $y$ and
independent of $H$. It is in $W_9$ by the
true clock pad. So $W_9$ is its localized
two-dimensional block at $y$ plus a single
line at $u$ (coming from the remainder of
$S$). At every outside proper row $v$ the
original scalar action is **pure on $P_4$**
and $\widehat A h=\widehat A s=0$, since all
these normalized output defects are in $W_9$.

At the first such $v$, if all previous $h$
at $y$ were flat then both $h,s$ are flat
on the respective $y,u$ groups. The two
zero marks kill their pooled taps and leave
only origin/self, impossible by pure $P_2$.
Thus an early nonflat $h$ must have occurred,
so the displayed affine relation holds on
the earlier $y$ group. Its $\nu$ is live:
if zero, then the genuine
$\widehat A s=\tau\widehat A h+s_u\,\mathrm{tap}_u=0$
kills the $u$ tap. Pure $P_4$ on only
$0,y,v$ is impossible by the sign polynomial
$t(t-v)(t-y)^2$. This justifies $\nu\ne0$
even if global nonproportionality occurred
later than the earliest unequal rows.

On the actual donor labels before and at
$v$, define the normalized marker
$s^\*=(s-\tau h)/\nu$.
It is single-valued with values $0,1,
u^3(2-u)/(2u-1),0$ at $0,1,u,v$.
Its pure output is zero by the two marks.
Thus the exact first pure $P_4$ calculation
of the [two-support replay](../dirk14-eight-old-one-local-axis-small-support-cap/README.md)
forces $u=(7\pm2\sqrt6)/5$ and
$v=5(u+1)/6$. The genuine $Xs^\*$ action
at $v$ is live by its exact primitive.
Its vector is in $W_8$ by actual shift
($X(S-\tau H)\in W_9$), and therefore earns
the extra line beyond $W_9$.
The actual $D_5$ defect at each pure row
is $\lambda$ times that true action, with
the same exact $\lambda=(2u-1)/9$ read at
the first pure row.

It is essential that the effective marker
stay flat while waiting for a new pure clock.
Let $C_4$ hull $0,1,u,v$.
At the $y$ group every actual $P_4$ row
action has the form $JP+hK_1(P)+s^\*K_2(P)$
with common coefficient functionals within
that numerical group by the localized
$W_9$ block. The old two $y$ rows with
unequal $h$ and the same $s^\*=1$ both have
zero scalar action on $C_4$ (their
donors are a subset). Thus $K_1(C_4)=0$
and $K_2(C_4)=-JC_4(y)$, which is live by
the exact two-support primitive.
Any waiting $y$ row must still have
$s^\*=1$ even if $h$ changes.
Similarly the one $u$ line makes $s_u$
(and $s^\*$ there) still fixed by the
nonzero $JC_4(u)$.
The waiting pure labels and origins
have both heights zero.
At a next distinct pure proper label,
the two true inputs $s^\*,Xs^\*$ and their
degree-five correction are therefore
exactly the pinned second pure calculation.
Its gcd $x^4(x-v)^4$ in both real
embeddings forbids a separated clock.
This closes the nonproportional branch.

## The y-component of S is proportional to H

Write $s|_y=\tau h|_y$ globally.
Then $W_{10}=\operatorname{span}(H,S)$ is
clock-invariant: $H$ is at $y$ and
$S-\tau H$ at $u$.
Put $G=N^\top S$; it cannot lie in
$W_{10}$, or that space would be invariant
under both $X,N^\top$ (since $N^\top H=S$)
and the causal quotient lemma would
contradict the original first two powers.
So $W_9=W_{10}+\mathbb R G$ and
$D_4-\lambda G\in W_{10}$.

If there is an early nonflat $h$ at $y$,
the true cubic hull and proportional
$s|_y$ force $JC_3(1)=0$, hence $y=2u$.
The live $\beta$ keeps waiting $s_u$ flat.
At two $y$ rows with different $h$, the
actual $\widehat A s=\tau\widehat A h+
s_u\,\mathrm{tap}_u$ has constant part
$s_u J L_u(y)$ in that same-label
height, where $L_u$ is the degree-two
scalar cardinal of $u$ on $0,u,y$.
The true $tC_3$ action vanishes on the
donors; comparing distinct heights makes
its constant $J(tC_3)(y)+\lambda s_u JL_u(y)=0$.
At the genuine Simpson relation $y=2u$,
these two primitives are $-4u^5/15$ and
$4u/3$, respectively. Thus
$\lambda s_u=u^4/5$ exactly.
At the first different pure $v$,
$G/w=s_u\,\mathrm{tap}_u$ because
$\widehat A h=0$. So the fourth defect
is $(u^4/5)\,\mathrm{tap}_u$,
giving the
[Simpson successor collision](../dirk14-eight-old-one-local-axis-simpson-cap/README.md)
from actual $P_3$ on $0,u,2u,v$.
No nonzero $G$ value at $v$ was assumed.

Finally, suppose the earlier $h$ is
flat until the first such $v$.
The zero $h$ mark kills the $y$ tap,
and pure $P_3$ on $0,u,v$ forces
$v=2u$ with Simpson taps.
Here $G/w=s_u\,\mathrm{tap}_u\ne0$
at $v$, and its true fourth defect
again gives $\lambda s_u=u^4/5$.
While waiting for the next different
proper label, consider the first change
of $s$ at $u$ or of $h$ at $y$.
If it is a change of $s$ at $u$, the
$y$ heights are still flat $1/6$ and
its actual tap is $6s$. Evaluate the
true scalar degree-three polynomial
$t(t-u)(t-2u)$, which only sees that
$y$ tap. The coefficient of $s$ after
moving terms is $\beta-6(1-u)(1-2u)
=-9u(u-1)\ne0$, so $s$ is unchanged.
If instead a first nonflat height
appears at $y$, the $u$ heights are
still flat and $s|_y$ proportional
to $h$. The actual $P_3$ action at
$y$ is therefore $J+hK$ with a fixed
same-label coefficient. The pooled
$u$ tap is $JL_u(y)+hK(L_u)$ on the
four distinct labels $0,y,u,2u$.
Also $G/w=\tau^2 h+s_u\,\mathrm{tap}_u$.
Comparing the true degree-four
vanishing hull at the two $y$ rows
with different heights would force
its corrected Simpson constant to
vanish at $y$, which is separated
from $0,u,2u$. This is the same
nonzero exact residual from the
Simpson replay. So this change is
also impossible. All other groups
have both heights zero by support.
The next distinct pure label has
the same guarded Simpson degree-four
obstruction. This exhausts the
proportional branch.

## Scope and replay

The result excludes zero and one exterior
S-support group when $H$ has one numerical
support group. It permits arbitrary true
copies **within** that H group, not an
assumption that there is one coordinate.
Two or more exterior S groups remain
outside this result.

Run python3 -B replay.py with SymPy,
compare expected.txt and run sha256sum -c SHA256SUMS.
It checks the affine ingress and replays
both pinned exact pure/Simpson calculations.
