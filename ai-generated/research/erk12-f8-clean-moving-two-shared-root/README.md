# A real clean-twin prefix pays two successive shared receivers

This is the signed independent-action branch of the F8 seven-old
width-twenty architecture, now with real moving \(s,u\) and true
reverse chronology
\[
                          p_1,\ s,\ u,\ p_2,\ t,\ r .
\]
The genuinely new literal receiver \(r\) uses a nonzero earlier
\(t\) coefficient, after both true cubic-clean \(p\) twins.
The earlier fixed-fibre immediate-next obstruction
does not apply: this is a different isolated early geometry.
**It is an exact two-shared-receiver prefix, not an order-twelve
tableau or a higher complete ordinary-order result.**
The three final unshared rows and the higher forward pairings
are not supplied by this packet.

## Original equations and rigorous enclosure

Use local \(p=1\) units for the old taps and physical clock \(Y/\tau\).
The unknowns are
\((s,u,\delta_u,t_{\rm phys},r_{\rm phys})\).
As in the
[first exact shared root](../erk12-f8-clean-moving-first-t-root),
the two original linear early moment equations give \(w_p,w_u\);
then the original dirty moment is retained as an equation.
The real \(\tau\) is obtained from the original affine pure frame, not
from a fictitious extra adjustable clock. At each trial \(t_{\rm phys}\)
the quartic \(Q_4\) is determined by the two actual scalar nodal moments
and two actual dirty cofactor ratios, exactly as before.
The quartic basis's leading coefficient is \(70\), with the same
normalization kept in its raw cofactor reads throughout.

The five equations solved are:
1. the original dirty primitive at the first three pooled labels;
2. the original first-shared-\(t\) read on \(Y^2(Y-1)(Y-t)\);
3. the other original first-shared-\(t\) read on the exposed quadratic;
4. the exact quartic node equation \(Q_4(r_{\rm phys})=0\);
5. the collision-free physical divided-difference condition for the
   next original pair, proved in the
   [quadratic reduction](../erk12-f8-clean-moving-quadratic-next).

The fifth condition is imposed as the actual integral of the
degree-five primitive times the five unused clock factors.
It is not a numerical minor evaluated at an approximate quartic root.
In the source, a scalar multiple of the two genuine \(\ker\chi\)
test inputs kills the new \(r\gets t\) coefficient.
Their remaining \(s,u\) discrepancies are a common multiple of
\(Y(Y-1)(Y-t)\). Subtract this already-paid cubic to obtain the
compensated primitive for that integral. Independent true-word replay
and the explicit \(Z\)-direction solution bind this expression
back to both original equations.
Here \(Z(Y)=Y(Y-1)(Y-s)(Y-u)\) and \(Z(t)\ne0\),
so the actual \(r\gets t\) tap is uniquely recovered.

The exact rational box of radius \(10^{-90}\) has center near
\[
 (1.3388678882,\ .8035401003,\ 26.64329651,\
       -.16021971595,\ .03134806165).
\]
Outward automatic differentiation checks the preconditioned map
on the entire box, including every divided pivot.
Its center displacement is \(<10^{-111}\); its maximum row-sum
contraction is \(<10^{-34}\).
Thus it maps the closed box strictly into itself.
The preconditioner is invertible because the derivative product
is within norm less than one of the identity.
The unique fixed point is therefore a zero of the original five
equations, not just of a numerically projected system.

The four physical quartic roots are bracketed independently
near \(0.03134806,0.36743891,0.66539435,0.89319783\).
The first is the literal next shared \(r\).
All distinct physical scalar labels are separated by \(>.0175\).
The ten exact cardinal masses have both signs and
all satisfy \(.0299<|b_i|<2.04\).
Physical \(p,s,u,t\) are negative (the order is chronological,
not a sort by clock). The real \(r\gets t\) tap is normalized
in local units and lies strictly between \(2.73\) and \(2.74\);
both of the actual \(r\gets s,u\) taps are live too.

## Original rows and independent lower word bind

The next two quartic labels are the genuine dirty old mates \(a,b\).
For their old three-coordinate prefix the exact clean-\(p_1\) formula
is \(b(b-a)/[a(2-3a)]\). The two old dirty directions
and the four true cubic decoder clocks \(0,1,t,r\) are independently
guarded. The resulting true old word rank is six: use the four
clean Vandermonde columns, and \(d,Cd\) on the two dirty sites.
Both \(p\) twins are actually cubic-clean. They differ on a genuine
fourth \(L(Cd)\) word, not only on a nominal coordinate.
The physical \(p_2\) has genuine \(s,u\) taps.

At \(t\), the earlier \(s,u\) taps are forced by the two genuine
cubic-action equations. At \(r\), they are similarly fixed once
the actual earlier \(t\) tap is found.
The ordinary cubic raw equations and the two dirty values
then construct the original strict rows, with both real \(p\) taps.
The three \(\ker\chi\) directions are paid algebraically, including
the absent-\(r\) direction \(Y(Y-1)(Y-t)\).
Choose another genuine power with \(\chi\ne0\): the actual
\(p_1,p_2\) coefficient split pays this direction in each row
without changing any cubic read. Both real splits and every
actual coefficient of \(t,r\) are nonzero.

An independent scalar clock/primitive recursion on the literal
raw prefix checks the 14 lower words and all 16 actual fourth
inputs. It binds the two-dimensional dirty/pure old-action frame,
the true \(\mu=p_1-p_2\) contrast, and both shared \(S\)-pairings
using all original raw data. This is an outward check of
the algebraic sufficiency described above, not a claim that
a small interval containing zero proves a polynomial equality.
No full rooted-tree census is claimed.

## Replay

Python 3 and python-flint; the replay is standalone.
The discovery program is not required.

~~~sh
set -o pipefail
python3 -B words.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
