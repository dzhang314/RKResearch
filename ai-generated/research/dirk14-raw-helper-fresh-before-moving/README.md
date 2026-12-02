# Two real shape controls for the actual late-helper head

This is the **moving construction behind the exact signed
seven-position head** in the
[fresh-before-helper fixture](../dirk14-raw-helper-fresh-before-seven/README.md).
It pays the same physical \(D_0,\ldots,D_5\) and three
original marked inputs, keeps the pending first-\(r\)
differences, and pays the true \(W_8\) \(r\)-column
response at the settled receivers. It leaves real scalar
attachment and all subsequent rows separate.

## A short independent primitive identity

Let the three distinct nonzero proper settled labels be
\(u,1,z\), with monic hull
\(\phi(Y)=Y^3-sY^2+tY-a\) and \(f=Y\phi\).
For the primitive \(J\) with zero constant, the remainder
of \(Jf/Y^2\) modulo \(\phi\) is
\[
 q_0=-sY^2/20+2tY/15-3a/10 .
\]
For real separated labels, \(s^2-3t>0\).
Coefficient comparison modulo \(\phi\) shows that
\[
 q_0=(cY+d)\phi'\pmod{\phi},\quad
 c=\frac{4t-s^2}{20(s^2-3t)},\quad
 d=-\frac{st}{60(s^2-3t)}
\]
if and only if
\[
                      9a(s^2-2t)-st^2=0 .
\]
Take \(c\ne0\) and \(w=-d/c\), with \(w\) distinct
from the proper sites and origin. The exact determinant
of the quadratic coefficient columns of \(q_0\),
\(\operatorname{rem}(Yq_0,\phi)\), and
\(\operatorname{rem}(J(Yf)/Y^2,\phi)\) is
\[
                    -a[9a(s^2-2t)-st^2]/21600.
\]
At each proper root \(y\) the first column has
\(q_0(y)=(cy+d)\phi'(y)\ne0\).
The first two columns are therefore independent and
the determinant identity makes the third a linear
combination. This proves that
\[
 \frac{J f(y)}{h_y}=R_1(y),\qquad
 \frac{J(Yf)(y)}{h_y}=R_2(y),\quad h_y=\tau y f'(y)
\]
for an affine \(R_1\) and quadratic \(R_2\), both with
zero at \(w\), and any \(\tau\ne0\).

## Actual moving reconstruction

The physical order is
\(0,1,r,u,1\text{ (return)},z,w\text{ (helper)}\),
and the separate later repeat is at \(r\).
Choose \(r\) distinct from these other labels and
with the original first-two scalar guards live.
The actual heights at \(r,u\) are the original
first-two formulas from the exact fixture.
Set
\[
 \tau=\frac{h_u}{u f'(u)},\quad
 \beta=\tau f'(1),\quad h_t=2\beta,\quad
 h_z=\tau z f'(z),\quad
 p_z=\tau(Yf)'+\alpha f,\quad
 \alpha=\frac{h_r-\tau(Yf)'(r)}{f(r)}.
\]
Thus \(p_z\) takes the original active values at
\(0,r,u,1,z\); the actual two trapezoid inputs
are \(h=p_z(Y)-3h_tg\). They remain distinct.

Let \(M=Y(Y-1)(Y-u)(Y-r)\).
Define the affine \(K=\mathcal T M\) from
\(K(u)=-JM(u)/h_u,\ K(1)=-JM(1)/\beta\)
and choose the quadratic
\[
              \mathcal T((Y-z)M)=-R_2+rR_1 .
\]
This prescribes the original \(P,C\) responses
unambiguously. In fact \((Y-z)M=(Y-r)f\),
so its actual scalar primitive is paid at \(u,1,z\)
by the displayed ratios, and its desired pure
helper response is zero at \(w\).
At the earlier \(u,1\) rows combining this with
the original \(M\) law gives the separate actual
\(YM\) law. The trap \(g=-1/6\) gives the true
doubled primitive there, requiring effective
height \(\beta\), not a merged physical donor.
The fresh ordinary row and raw helper each use
a genuine \(P_4+g\) square on the six active
physical labels, distinguishing the two traps
through their opposite \(g\) values. The
fifth scalar comparison follows from the real
degree-five hull just verified. The helper
can have any nonzero raw amplitude, obtained
by scaling its weighted donor outputs, without
dividing by its zero individual weight.

For the first mark \(Jp_z/h=\alpha R_1\) at
the three proper settled labels. The shifted
input \((Y-w)H\) has scalar representative
\(k=\operatorname{rem}((Y-w)p_z,(Y-z)M)\)
plus the original \(-3h_t(1-w)g\).
Writing \(e=[Y^4]p_z=\alpha+5\tau\), an
integration by parts gives on the settled labels
\[
              Jk/h=-6\tau R_2+(er-\alpha w)R_1 .
\]
Both ratios vanish at \(w\), where the actual
helper has only the \(\mathcal T\) and \(g\)
terms. For the original transported \(r\) column
the input representative is \(f\), supported
only at the numerical \(r\) among the active
columns; its primitive read is exactly \(R_1\).
Thus that ratio is affine, a real improvement
over the merely quadratic \(W_8\) budget.

These are identities on **causal physical
inputs**, not a similarity of a whole tableau.

## Exact moving anchors

The replay checks the symbolic determinant, and
then rebuilds three full literal signed heads:
\((r,u)=(1/2,1/5),(3/7,1/5),(1/2,3/16)\).
The first reproduces the published cubic
\(\beta\)-embedding identities. All true head
guards, strict first-\(r\) differences, 42
original \(D_j\) checks and 21 original marked
checks plus the actual \(r\) tap are replayed
for each anchor.

With \(s=1+u+z,\ t=u+z+uz,\ a=uz\), the
symmetric shape equation is a cubic in \(z\).
Both relevant partial derivatives are nonzero
at the original real anchor. The implicit
function theorem gives a genuinely moving
local \(z(u)\), and \(r\) enters independently:
none of the three shape clocks or the helper
orientation imposes an equation on \(r\).
The physical pivots and strict nonzero tests
remain live near the anchor. This is a
two-control local head, not an all-real
topology claim or a scalar attachment.

Requires Python 3 and SymPy; no predecessor code imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B head.py | diff -u expected.txt -
