# An exact zero-self eighth in the quadratic-P/Q, wider-W9 frame

This is a positive real eight-row **literal reverse
prefix**, independent of any old data or scalar rule.
It pays all 80 original low comparisons on the
[wider grade-nine chart](../dirk14-wide-w9-six-and-gates/README.md),
including the independent $A(Y^2h)$ read. The eighth
self is exactly zero, with a live original returning
height. No signed scalar rule, ninth row, full ordinary
order-14 method, or change in the stage bound is claimed.

## Exact upstream shape in a degree-nine field

Begin with the same unscaled first proper clocks
$(r,u,z,v)=(1/2,1/5,7/10,87/100)$ as the separated
[seventh fixture](../dirk14-wide-w9-actual-seventh/README.md).
This calculation constructs the algebraic shape
independently and does not treat a small seventh
height-polynomial coefficient as an exact zero.

Let $s,t$ be the actual third/fourth proper heights and
$p$ the quartic interpolating the origin and these first
four proper heights. Write $M$ for the hull of those
five numerical labels. Fit $V$ at the first three
proper ratios $Jp/h$ and $W$ at the four ratios
$J(Yp)/h$. The first original fourth-mark equation
is $F_4=Jp(v)-tV(v)=0$. On this equation
$(Jp-pV)/M=B_0$ is an exact affine quotient.
The seventh-height correction is chosen to be
**exactly zero**, so its height is $p(w)$. Choose
$w=-B_0(0)/[Y]B_0$ from the first seventh mark
using its live leading divisor. The second original
mark is $F_7=B_1(w)=0$ with
$B_1=(J(Yp)-pW)/M$.

The exact resultant of the cleared $F_4,F_7$ in $t$
has irreducible factor degrees $1,3,9$ (multiplicities
$4,2,1$). Select the unique narrow isolated real root
of the degree-nine factor in $(-.0542,-.0541)$ for
$s$, and compute $t$ from the preceding linear
subresultant with nonzero coefficient. Substitute
back in the **original** two equations, with the
original nonzero division guards. The third true
seventh primitive condition $c(w)q_2(w)+B_2(w)=0$
holds exactly in this same field, where $c$ and
$B_2,q_2$ are the actual proper-hull quotients
from the wider-$W_9$ gate. Thus there are five
separated genuine proper heights represented by
the quartic $p$.

## Solve the actual zero-self return in shape units

Let $M_6$ be the origin/five-proper numerical hull.
For $j=0,1,2$ let $p_j$ be the remainder of $Y^j p$
modulo $M_6$, let $V_j$ interpolate $Jp_j/p$
at the five live proper labels, and use their
exact quotients $B_j=(Jp_j-pV_j)/M_6$.
The true degrees of $V_0,V_1,V_2$ are $2,3,3$.

This time choose the resulting $1$ return by moving
the actual proper clocks relative to the fixed first
physical $1$. Working in shape units, if the returning
numerical label is $\theta$ and its contracted height
is $p(\theta)+eM_6(\theta)$, the **zero-self** true
mark equations are $B_j(\theta)=eV_j(\theta)$.
Indeed the only physical input differences from the
representative $p_j$ would occur at the new self
column; all such taps vanish at zero self. The other
older taps are still selected by their actual
degree-five scalar and $g$ comparisons.

Guard $V_0(\theta)\ne0$. The two undivided tests are
$B_1V_0-B_0V_1=0$ and $B_2V_0-B_0V_2=0$.
Their exact monic gcd in the degree-nine field
is $Y(Y-\theta)$ with a live nonzero $\theta$.
At this root take $e=B_0(\theta)/V_0(\theta)$;
the original three marks are paid with nonzero
contracted height and $M_6(\theta)\ne0$.
This proves a real root, not a sign inference at
the maximum of a nearly squared residual.

## Original unpooled rows rebuilt

Map the candidate return $\theta$ to the literal
label $1$ by $\alpha=1/\theta$, and scale the five
proper actual clocks by $\alpha$, leaving the
origin and first physical $1$ unchanged. Scale
the heights by the actual factor
$h_{\alpha r}/h_r$, where
$h_r=r^3/[36(r-1)]$, and double the scaled
contracted returning height for the actual
second physical $1$.

The replay does **not** rely solely on formal
transport of the contracted laws. It builds all
eight actual causal rows in the exact field,
with original scalar powers, the two opposite
physical $g$ values and both unequal $1$ heights.
At the return the literal seventh-donor
$P_5+g$ square gives the earlier taps and the
actual eighth self is precisely zero. All three
original marked read columns $h,Yh,Y^2h$ are
checked on the same full physical rows. There are
**80 original equalities**, no numerical residual
tests replacing them. Both $P,Q$ have genuine
degree two and $S$ genuine degree three.

The actual $\alpha$ is in $(1.6002,1.6003)$,
the returning height in $(-.2427,-.2426)$, and
the seventh self in $(.164,.165)$. Apart from
the intended $1$ pair every clock gap exceeds
$.029$. None of these results imports signed
scalar masses or old-scale orientation from
the constant-cofactor ninth of another frame.

## Replay

SymPy and python-flint. All row equalities use the
algebraic field; the small Arb portion gives only
strict interval guards. No predecessor source is
imported by this replay.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
