# Co-site first quiet and pure suffix in the four-leader two-anchor bank

**Scope.** Consider an actual real lower-triangular C(2) old bank
with physical origin, two live cubic anchors at distinct nonzero
clocks $a,b$, and then four live $f$ leaders at four distinct
nonzero clocks $r,z,v,u$. In this prefix $h=Ac^2-c^3/3$ is
supported on the anchors, and $f=Ah-hS(c)$ where $S$ is the
affine fit of $(Ah)/h$ there. The next row is pure through
rooted size seven at the nonzero clock normalized to $1$.
Assume the actual cumulative discrepancy ranks
$\dim F_6=4,\ \dim F_7=5$. The pure clock is allowed to
coincide with any of the four leaders. The claim is that
it must be the **fourth** leader, and no distinct pure
clock other than $0,1$ can subsequently appear before
a new dirty row. Thus this rules out the stated route
with six dirty rows and six **distinct literal pure copy
clocks** in a twelve-row old bank. It is not an exclusion
of old banks allowing another dirty row or a different
decoder, and not a whole-method bound.

## The undivided first-quiet calculation

Let $P_j$ denote coefficient polynomials of degree at most $j$.
The actual clock pads give $F_6=hP_1+fP_1$ and
$F_7=hP_1+fP_2$ by the support and ranks. As in the ordinary
primitive actions, $Ac^j-c^{j+1}/(j+1)\in F_{j+2}$ by the
unary corolla tree. Remove the anchor columns using the
actual two marked actions $Ah,A(ch)$, whose inverse uses
$h_a h_b(b-a)\ne0$. On $h=0$ rows, the resulting scalar
action is $Jp(y)+q_y\mathcal K(p)(y)$ where
$Jp(y)=\int_0^y p(t)\,dt$, $q$ is a fixed nonzero rescaling
of $f$, and the multiplier $\mathcal K(p)$ has degree at
most one for $\deg p\le4$ or two for $\deg p\le5$.
The actual $Aq,A(cq)$ are $q_yR_0(y),q_yR_1(y)$ off the
anchors, with the multiplier degrees $1,2$, by unary padding.

Interpolate the actual $q$ on $(0,r,z,v,u)$ by $P$ of
degree at most four. Put $C_5=t(t-r)(t-z)(t-v)(t-u)$,
$E=JP$, $T=J(tP)$, $D=R_0-\mathcal K(P)$ and
$U=R_1-\mathcal K(tP)$. On all four actual leaders and at
the origin, $E-PD$ and $T-PU$ vanish. Hence

$$
E-PD=kC_5,\qquad T-PU=C_5 V,\qquad \deg V\le1 .
$$

At the pure row at $1$, both anchor taps are zero. Let
$s$ be the **physical self tap**, not the pooled weight
at that label. On its original old off-anchor donors the
mark is $P(c)$; at self it is zero even if another donor
has the same clock. The unpadded scalar and marked actions
give the undivided equations

$$
sC_5(1)=JC_5(1),\qquad s P(1)=E(1)=T(1).
$$

If $k=0$, $E=PD$ and differentiating with
$D=d_0+d_1t$ gives $(1-d_1)P=DP'$. At the least nonzero
power of $P$, since $P(0)=0$, $d_0=0$. Then only one
monomial degree can occur, contradicting $E(1)=T(1)$.
Thus $k\ne0$ and $\deg P=4$; normalize $P$ monic.

Integrating the first identity gives
$kJC_5=(t-d_0)E-(1+d_1)T$ by parts. At $1$, this
equals $-D(1)E(1)$. Substituting the two undivided
equations and the first primitive identity gives
$sE(1)=s[kC_5(1)+P(1)D(1)]=0$. If $s=0$ or not,
$sP(1)=E(1)$ then gives $E(1)=T(1)=0$. This does not
divide by $C_5(1)$. If $1$ is one of the four leaders,
$P(1)\ne0$ by its liveness; if it is separated, the
first identity forces $P(1)\ne0$. In either case
$s=0$ and $JC_5(1)=0$.

Now $P=tA_3$ and
$A_3=t^3-\sigma t^2+6(\sigma-1)t/5-(3\sigma-4)/10$
from the two primitive moments. The excluded $\sigma=2$
gives $P(1)=0$, and $\sigma=4/3$ gives a double origin
in $E-PD$, impossible for the original $C_5$.
Writing $F=T-tE$, reduction of the divided-by-$t$
relation $k(F-P(U-tD))=(E-PD)(V-tk)$ modulo $A_3$
makes the coefficient columns of $E/t,E,F/t$
dependent. Their determinant is
$-(\sigma-2)^2(3\sigma-4)^2(7\sigma-12)/12000000$.
Therefore $\sigma=12/7$ and

$$
P=t\big(t^3-\tfrac{12}{7}t^2+\tfrac67t-\tfrac4{35}\big).
$$

Its third moment $\int_0^1 t^2P$ is zero as well.
Integration of $E-PD=kC_5$ against $1,t$ proves
$\int_0^1 C_5=\int_0^1 tC_5=0$. The literal quiet row,
with self zero, is consequently degree-six exact on
the five actual predecessor labels, by dividing a
degree-six polynomial by $C_5$.

## Causality forces the quiet to coincide with the fourth leader

The marked moments with degree-six exactness give the
four-node cofactor identity
$w_xP(x)(C_5/t)'(x)=\lambda\ne0$ at $r,z,v,u$:
they annihilate $1,t,t^2$, and if the vector were zero
exactness on $t$ would fail. Put $C_4=C_5/(t-u)$.
It annihilates the scalar off-anchor donors in each of
the **first three** actual leader rows. Thus
$JC_4(x)/P(x)$ is affine on $r,z,v$. Its three-node
cofactor sum, using the previous four-node identity,
gives $\sum_x w_x(x-u)JC_4(x)=0$; the omitted origin
and fourth-site terms are zero. Exactness pays its full
degree six. Integration by parts and the two $C_5$
moments give

$$
0=\int_0^1(t-u)JC_4(t)\,dt=\frac{(1-u)^2}{2}\int_0^1 C_4(t)\,dt.
$$

If $u\ne1$, it follows that $C_4$ is orthogonal to
$1,t,t^2$ (use $C_5=(t-u)C_4$ and the two moments).
As both $P$ and $C_4$ are monic quartics with an origin
root, write their difference $tS_2$ and test against
$S_2$. Positivity of $\int_0^1 tS_2^2$ implies $P=C_4$,
contradicting three live leader heights. Thus $u=1$.
Here $D(1)=0$ by $E(1)=C_5(1)=0$ and $P(1)\ne0$, so
$D=d_1(t-1)$ on this surviving prefix shape.

## Literal next pure row, with no pole assumptions

Inductively allow waiting pure copies at $0,1$.
For a prospective next pure row at clock $y$, let
$a_y$ be its actual self tap. The anchor taps vanish.
Apart from the self, all off-anchor donors kill $C_5$.
Their true $(c-1)q$ values equal the evaluations of
$(t-1)P$; this holds even at pure copies of $1$
because the centered factor kills them, and at $0$
because $P(0)=0$. The actual scalar and centered
marked actions give

$$
a_y C_5(y)=JC_5(y),\qquad
a_y(y-1)P(y)=T(y)-E(y).
$$

These are valid also for $C_5(y)=0$ or $(y-1)P(y)=0$.
Eliminate $a_y$ by cross multiplication alone.
Using $D=d_1(t-1)$ and the integrated hull identity,
the resulting zero, multiplied by $k$, would be

$$
(T-E)E+(t-1)P(T-tE)
=-\frac{2t^4(t-1)^4(7t^2-7t+2)}{3675}
\quad\text{at }t=y.
$$

The quadratic is $7(t-\tfrac12)^2+\tfrac14>0$.
Therefore $y=0$ or $y=1$, including all cases where
$y$ might equal an earlier dirty leader. This proves the
pure-suffix restriction with no silent pooling of the
actual mark or its self coefficient.

## Replay

Exact standalone SymPy arithmetic, with no prior packet imports:
```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
