# One live origin f-copy does not repair the two-anchor four-mark prefix

**Scope.** Consider an actual real lower-triangular C(2) bank.
Its initial origin is followed by two live cubic anchors with
distinct nonzero clocks $a,b$. The actual $h=Ac^2-c^3/3$ is
supported on those two rows in the prefix. Put $f=Ah-hS(c)$,
with $S$ the affine fit of $(Ah)/h$ at the anchors. Then come
four physical live $f$ rows, one at the origin and three at
distinct nonzero clocks $r,z,v$ in their physical order.
The live origin may appear at any of the four positions
among these leaders. The next physical row has nonzero
clock and is pure through rooted size seven. The actual
discrepancy ranks are $\dim F_6=4,\ \dim F_7=5$, where
$F_j$ spans original ordinary stage discrepancies.

This prefix is impossible, whether the first proper quiet
clock is separated from the proper leaders or coincides with
one of them. No stage-bound claim outside this graded
two-anchor prefix is made. The proof permits signed row
coefficients and no monotonicity of clocks is needed.

## Literal grade conditions

Let $q$ be any nonzero constant rescaling of $f$. Disjoint
physical anchor support and three distinct live $f$ clocks,
by actual clock padding, give $F_6=hP_1+fP_1$ and
$F_7=hP_1+fP_2$ from the stated ranks. Here $P_j$ denotes
coefficient polynomials through degree $j$. The two actual
reads $Ah,A(ch)$ determine the contribution of the anchor
columns to a scalar polynomial probe as $q_y\mathcal L_y(p)$,
with $\mathcal L_y$ affine in $y$; the inversion uses
$h_a h_b(b-a)\ne0$. Thus at an off-anchor row the scalar
action with the two anchor columns removed is
$Jp(y)+q_y\mathcal K(p)(y)$, where $Jp(y)=\int_0^y p(t)\,dt$.
For a fixed polynomial $p$, the multiplier is affine if
$\deg p\le4$ and at most quadratic if $\deg p\le5$,
using $A c^d-c^{d+1}/(d+1)\in F_{d+2}$.
The original marked outputs of $Aq,A(cq)$ on these rows
are $q_yR_0(y),q_yR_1(y)$ of multiplier degrees $1,2$,
by the actual unary pads of $f,cf$. At the quiet row all
four marked actions are zero, so its anchor taps vanish
and its scalar rule is exact through degree five.

At the live origin, scalar donors off the anchors have
clocks among $0,r,z,v$, including its physical self.
With $C_4=t(t-r)(t-z)(t-v)$ the two original probes
$C_4,tC_4$ give $\mathcal K(C_4)(0)=\mathcal K(tC_4)(0)=0$:
both off-anchor reads and both primitives at zero vanish,
whereas the live origin mark is nonzero. This uses the
actual origin row, even if some of its taps are still
chronologically unavailable.

If the live origin comes before the first proper mark,
its off-anchor donors are only at zero. The actual exact
quadratic outputs at zero require its two anchor taps to
annihilate $t,t^2$. Their two-by-two determinant is
$ab(b-a)\ne0$, so the taps vanish. This contradicts
its nonzero actual $Ah=f$ there.

## Quiet at one of the proper marks

If the quiet clock is a proper leader $y$, all its eligible
off-anchor donors are roots of $C_4$. Thus
$JC_4(y)=J(tC_4)(y)=0$. Substitute $t=yw$; the two other
proper labels, scaled by $y$, are the roots of
$w^2-w+1/5$ by the two moments against $w(1-w)$.
This follows by independence on affine polynomials from
the strict positive integral of their square. Consequently

$$
JC_4(t)=\frac{t^2(t-y)^2(2t-y)}{10}.
$$

The actual dirty row at $y$ reads zero on the off-anchor
$C_4$ probe, so $\mathcal K(C_4)(y)=0$. The affine
$\mathcal K(C_4)$ also vanishes at zero and is therefore
identically zero. At the other proper leaders the same
off-anchor probe would make $JC_4$ vanish, contrary to
the displayed formula: neither other label is $0,y,y/2$.

## Separated quiet forces a unique predecessor hull

Otherwise normalize the quiet clock to $1$, distinct from
$0,r,z,v$. Interpolate the vector $cq$ on the five numerical
off-anchor labels $(0,r,z,v,1)$ by a polynomial $P$ of degree
at most four. This is a genuine scalar interpolation even
though $q$ itself is split at zero: the two original zero-clock
coordinates both have $cq=0$. Thus $P(0)=P(1)=0$ and
$P(x)=xq_x\ne0$ at the three proper leaders. The original
quiet $A(cq)=0$ gives $\int_0^1P=0$.

Since $\mathcal K(C_4)$ is affine and vanishes at zero,
there is a constant $\eta$ with $JC_4(x)=\eta P(x)$ at
$r,z,v$, by testing the original proper rows. Put
$C_5=(t-1)C_4$. Exactness of the quiet scalar rule gives
$\int_0^1 C_5=0$ and so its applied value on $JC_4$ is
$\int_0^1(1-t)C_4(t)\,dt=0$. The proper leader terms
sum to zero by the $P$ moment, and the origin primitive
vanishes. Hence $w_1 JC_4(1)=0$. The endpoint
cardinal has $w_1=JC_4(1)/C_4(1)$, with the denominator
nonzero by the separated premise. This forces
$JC_4(1)=w_1=0$, and $\int C_4=\int tC_4=0$ over $[0,1]$.

Thus $C_4=tA_3$ with

$$
A_3=t^3-\sigma t^2+\frac65(\sigma-1)t-\frac{3\sigma-4}{10};
\qquad \sigma\ne4/3,2 .
$$

Those exclusions follow by evaluating $A_3$ at the
two distinct endpoints. The polynomial $JC_4-\eta P$
vanishes at the five off-anchor labels, so by its leading
coefficient it is $C_5/5$. Here $\eta\ne0$: otherwise
differentiate $JC_4=C_5/5$ at $1$, obtaining
$C_4(1)=C_4(1)/5$ with $C_4(1)\ne0$. Define
$P_* = JC_4-C_5/5=\eta P$.

For $A(cq)$ the actual off-anchor data are $P(c)$,
including at the live origin. On that row
$R_1(0)-\mathcal K(P)(0)=0$ because $q_0$ is live.
Thus $R_1-\mathcal K(P)$ is $t$ times an affine polynomial.
The actual read at each of $r,z,v$ gives $JP(x)/P(x)$
affine there. Equivalently the three coefficient columns
of $P_*/t$, $P_*$, and $JP_*/t$ modulo $A_3$ are dependent.
Their exact determinant is

$$
\frac{(\sigma-2)^2(3\sigma-4)^2(7\sigma-12)}{10000000}.
$$

It follows that $\sigma=12/7$, independently of any
inverse of the reduced polynomials. Rescale $q$ to take
$P=t(t-1)(t^2-t+1/5)$, since $P_*=(4/35)P$ in this case.
All remaining tests use the actual placement of the
live origin, not a virtual correction to earlier rows.

## The remaining origin chronologies

**After one or two proper leaders.** Use
$C_3=t(t-r)(t-z)$ with the first two proper labels.
It kills the scalar donors of the live origin and of
both first proper leaders. Therefore the original affine
$\mathcal K(C_3)$ vanishes at zero, and
$JC_3(r)/P(r)=JC_3(z)/P(z)$ is necessary. The numerator,
divided only by the nonzero $rz(r-z)$, is the symmetric
polynomial in $r+z$ and $rz$ checked in the replay.
With $r+z=12/7-v$ and $rz=4/(35v)$, clearing $102900v^2$
and reducing modulo $A_3(v)$ gives
$-6(49v^2-56v+8)$. The quadratic is coprime to $A_3$:
the explicit Bézout identity is also replayed. Thus no
ordering of the three proper roots passes these two
placements.

**After all three proper leaders.** Before the origin split,
the actual $q$-donor polynomial is

$$
U=-t(15t^2-20t+6)/20 .
$$

Indeed $U(0)=0$, and it agrees with $P/t$ at the three
proper roots (their difference is a multiple of $A_3$).
In those three physical rows the true unpadded $Aq$ condition
requires $JU(x)/U(x)$ affine on $r,z,v$, since
$\mathcal K(U)$ is affine. The three coefficient columns
of $U,tU,JU$ reduced modulo $A_3$ have determinant
$1/49000\ne0$. This last obstruction precedes the split:
the new origin's actual column is not available at any of
those three rows.

These tests exhaust all four placements under the stated
literal prefix assumptions.

## Replay

Self-contained exact Python/SymPy:
```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
