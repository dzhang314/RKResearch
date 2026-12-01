# The literal fourth reverse row is forced in the separated-repeat prefix

This is a scoped necessary condition for the real 12-old/8-new
degree-seven fold with one **disjoint** new repeated label, all
eight physical new weights live, and reverse start $(s,t,s)$
with $s\ne t$. The other six numerical new labels are singletons.
It uses all old hypotheses of the
[clock/unary transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md),
including the two zero endpoint values and some live old
value of the true sixth scalar correction.
The forced next separated clock excludes continuation of the
[certified small-perturbation scalar-and-three-row fixture](../dirk14-degree-seven-c2-two-anchor-late-repeat-three/README.md).
It is not a cap for other scalar data in this repeat timing.

## Actual high spaces and calibration

Let $V=e_a-e_b$ for the two physical copies at $s$, in
reverse order, with real weights $w_a,w_b$.
There are seven distinct numerical new clocks, all off $B$.
The actual $BP_6\subset Z_{12}$ and $BP_7\subset Z_{13}$
give $D_0,D_1\in\mathbb RV$. At the first reverse row,
$D_1(a)-sD_0(a)=w_a s^2/2\ne0$, so $V\in W_{12}$.
The true later weighted transpose column $N^\top V$
belongs to $W_{11}$; its entry at the intervening $t$
is live because the actual first C(2) off row must tap
the earlier physical $s$ and cannot use the later one.
Its numerical pool is therefore the full seven-site
cofactor of $BP_5$. The two clock pads and vertical
unit give $Z_9=BP_3$. Then $\gamma_6\in BP_3$ and
$K_6+\gamma_6$ has degree exactly eight, by the
true correction moments, two endpoint zeros, and
a nonzero actual old value (otherwise factor the
endpoints and test their polynomial square).
Together with the two lower old directions in $Z_8$,
this gives $W_{11}=\mathbb RV+\mathbb RH$,
$W_{10}=\mathbb RV+HP_1$, $W_9=\mathbb RV+HP_2$ and
$W_8=\mathbb RV+HP_3$, with $H$ the real advanced
cofactor after removing a multiple of $V$.
Choose its first physical coordinate to be zero.

Scale the first off clock $t$ to $1$, and write
$r=s/t$. Rescale the two mode vectors by $w_a$,
so the vertical input $u$ has first value $1$ and
returned value $-w_a/w_b$. The cofactor mode $h$
has first value zero, and its value at the off
clock $1$ is the actual first head tap
$h_1=1/(2(1-r))$. The weighted reverse action on
this $u$ is $A u=h+\delta u$,
where $\delta$ is the first head self. The scalar
powers have the true local form $Jp+h K(p)+u d_p$,
with $K(t^2)=\mu=(1-r)(1-3r)/3$ from the first
off row. The cubic multiplier $T_3$ is affine
and $A h=h R_0$ with $R_0$ affine: the possible
vertical term in the latter is zero on the first
physical row because its height is zero. These
degrees follow from the true annihilator spaces
and unary transfer, not a guessed high marking.

Put $m=(w_a+w_b)/w_b$. From the true $D_0,D_1$
at the returned row, the actual tap into clock
$1$ is $P=-m r^2/(2(1-r))$. If $m=0$, this
tap is zero and the two head rows have equal
totals (the first is just its self); their
vertical input is then a constant on both,
which would give zero cofactor pool at $s$.
That is impossible, so $m\ne0$.
The true cubic defect at the returned row
gives $\mu h_r=m r^2(r-3)/6$. The height $h_r$
is live because the numerical pool at $s$ is
live and the earlier physical height was
normalized to zero. Hence $r\ne1/3,3$.
Neither $r=0$ nor $r=1$ is allowed by the
actual disjoint clocks. Define the live
split-normalized height

$$
             R=h_r/m=\frac{r^2(r-3)}{6\mu}.
$$

At a later row, if the scalar pooled head tap
is $\Omega_r$ and its own height is $g$, then
$A u=g$ there. The actual tap into the **later**
head contributes $R(\Omega_r-g)$ to its
$A h$ output, by splitting the two true
physical taps. This calculation divides by
the earned nonzero pooled weight. In
particular the pool controls real taps,
not just the scalar head sum.

## Literal fourth equation

At a prospective separated fourth clock $x$
in units of $t$, the first three primitive
actions determine the scalar taps on
$(r,1,x)$ from the true functional
$Jp(x)+\mu g[t^2]p$, with $g$ its actual
height. Use the cubic polynomial
$C=(t-r)(t-1)(t-x)$, which vanishes on
all its scalar donors. Its unpadded
equation is $JC(x)+gF=0$, where
$F=T_3(x)-\mu(r+1+x)$. The true marked
equation is

$$
R(\Omega_r-g)+h_1\Omega_1+g\Omega_x-gR_0(x)=0 .
$$

Here the three $\Omega$ are the just
determined scalar cardinals, linear in $g$.
The two affine calibrations $T_3,R_0$
from the first off and returned rows
are checked in the replay, and include
the actual returned self read. The
marked polynomial in $g$ is quadratic.
Eliminating it with the first equation
**without dividing by $F$** gives the
necessary zero

$$
\frac{x^2(x-r)(r-1)(x-1)
      \big[(r^2-6r+1)x+2r(r+1)\big]^2}
     {48(r-3)^2(3r-1)} .
$$

All prefactors are nonzero for an allowed
separated proper fourth. The denominator
of the resulting clock is also live:
$r^2-6r+1=0$ would force $r=0,-1$,
neither of which is a root of that
quadratic. Thus any true continuation
must have

$$
x=-\frac{2r(r+1)}{r^2-6r+1}.
$$

At the frozen actual scalar fixture, the
outward calculation puts $t x$ strictly
inside the already-used singleton root's
interval $(795/1000,797/1000)$.
That interval contains exactly one live
root of the scalar hull, by the six
separate root brackets and degree six.
It follows that none of the five other
actual singleton clocks can be the
fourth. A separated fourth was the only
remaining placement for the prescribed
single repeat. This does not put a bound
on a new choice of that scalar hull.

For a moving alternative, one may take
$r$ and $t$ genuinely varying and put
$s=rt$, $X_4=tx(r)$ into the scalar hull.
The original two marked cofactor
ratios are linear in that hull for
fixed clocks, together with the true
three scalar constraints. These
conditions are not certified in
this exclusion.

## Replay

Python 3, SymPy and python-flint.
Use the canonical three-row fixture
from `e6ba81f3`, and its two earlier
old-bank predecessors. The replay
verifies the undivided symbolic
eliminant and uses the actual directed
fixture for the fixed-clock exclusion.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
