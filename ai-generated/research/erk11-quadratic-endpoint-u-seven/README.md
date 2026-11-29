# The quadratic eleventh-row collision cannot follow a row-seven clean

**Real result.** Keep the maximal all-live rank-two nonhalf \(N=10\)
chart, a genuinely quadratic profile, and seven distinct active clean
clocks. The early chronology \((r,s,u,v)=(5,6,7,11)\) in physical rows
is impossible. By the [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md),
row 11 must be clean and its clock in this distinct chart is
\(v=c_{12}=1-ty\). If the previous clean is physical row 7, then
the first three early carriers must precede \(r\), so the
literal schedule is exactly the one named above. Other row-11
collisions, and the overall real 17–18 stage interval, are not
resolved here. The forward residual \(f\) can be either zero or
nonzero: no premise about it, reverse order, or scalar clock
ordering is used.

## 1. A literal one-charge adjoint and its collinear companions

Write \(\theta=1-y,\ Y=1-X,\ H=X(X-r)\), and
\(Q=2(t-2)Y^2+3yY-ty^2\), with the literal grade-two clean
selector \(U\) of model \(Q\). Let \(\mathcal I\) and
\(\mathcal J\) be the polynomial integrals from \(0\) to \(X\)
and from \(X\) to \(1\), respectively. Put
\[
 W=Q(X-\theta)(X-1)(X-v),\quad J=\mathcal J W.
\]
Let \(V_3=U(C-\theta)(C-1)(C-v)\) and
\(V_4=(C-u)V_3\), with numerical grades five and six.
As in the [double](../erk11-quadratic-double-reverse-mask/README.md)
and [single-mask](../erk11-quadratic-single-reverse-mask/README.md)
arguments, transpose paid forward rooted operations, never an
assumed reverse order condition. The vector \(h=A^*V_3\)
has carrier trace degree at most six by its three moment
pairings with \(\delta C^j,\ j=0,1,2\) (cost \(5+(3+j)\)).
The mask excludes the last three clean donors; hence
\(h\) vanishes at and after \(u\). At the seven distinct
carriers after row 7 (early 8–10 and the four late carriers)
its coordinates are all zero, so the full carrier trace is
zero. Its actual clean support is among \(0,r,s\).

The two vectors \(A^*V_4\) and \((A^*)^2V_3=A^*h\)
vanish at and after \(s\); their possible clean support is
among \(0,r\). Their carrier traces have degree at most seven:
the two pure pairings of \(\delta C^j\), \(j=0,1\), cost
\(6+(3+j)\) or \(5+(4+j)\) after transposition.
The same seven corresponding physical carrier zeros leave
one polynomial direction, so the traces are collinear, even
if either vanishes. Their paid backward scalar models through
test degree three are \((X-u)J+\mathcal J J\) and \(\mathcal J J\).
The scalar model of \(h\) is \(J\) through test degree four.
Each model follows by transposing one or two actual forward
primitives and integrating the model, at total grade at most ten.

Use
\[
 \begin{aligned}
 w_j&=\int W H X^j &(0\le j\le3),&
 m_j&=\int J H X^j &(0\le j\le2),\\
 n_j&=\int J\,\mathcal I(HX^j)&(j=0,1),&
 q_j&=\int J Q X^{j+1}&(j=0,1),\\
 B&=\int J\,\mathcal I(QX).&&&
 \end{aligned}
\]
All integrals without limits are over \(0\le X\le1\).
The \(m_j\) are actual one-charge moments \(m_j=m_0s^j\)
because \(H\) kills the first two clean coordinates of \(h\).
The charge \(m_0\) may vanish.
The \(w_j\) are actual two-charge moments at \(s,u\):
their multiplier times \(U\) has grade \(7+j\) and sees
exactly those two clean rows. Both ordinary charges are live,
since every clock difference in their multiplier, both
ordinary weights, and both selector values are nonzero.
Thus \(D=w_0w_2-w_1^2\ne0\) by the ordinary charge product
times \((s-u)^2\). For
\(S=w_0w_3-w_1w_2,\ T=w_1w_3-w_2^2\) we have
\(s+u=S/D,\ su=T/D\).

Read the collinear companions against \(H\) and \(XH\);
these kill both clean support rows. The carrier direction,
regardless of scale, forces the determinant
\[
 ((s-u)m_0+n_0)n_1-((s-u)s m_0+n_1)n_0
          =(s-u)m_0(n_1-s n_0)=0.                         \tag{1}
\]
The total grade of the two reads is at most ten.

## 2. The common edge supplies the zero-charge test as well

The literal grade-three selector \(U C\) kills all carriers
and the origin. Both adjoint companions have a possible
clean contribution only at \(r\); there their only possible
nonzero later input is \(s\). The \(U C\) pairing is paid:
\(3+(1+6)=10\) or \(3+(2+5)=10\).
Their reads against \(QX\) therefore carry precisely the same
actual outgoing weighted edge, with factors \(V_4(s)\) and
\(h(s)\), respectively. Their scalar expressions are
\(B+q_1-u q_0\) and \(B\).
The live ordinary isolated charge
\[
 w_1-u w_0=b_s H(s)V_4(s)
\]
comes from the two-charge row, while \(m_0=b_s H(s)h(s)\).
Cross-multiplication, without dividing by any edge or by
\(m_0\), yields
\[
 (w_1-u w_0) B-m_0(B+q_1-u q_0)=0.                       \tag{2}
\]
If \(m_0=0\), then \(m_1=m_2=B=0\).
If \(m_0\ne0\), combine (1), (2) and \(s=m_1/m_0\) to get
\[
\begin{aligned}
 G_0&=m_0m_2-m_1^2=0,\\
 G_1&=D m_1^2-S m_0m_1+T m_0^2=0,\\
 G_2&=m_0 n_1-m_1 n_0=0,\\
 G_3&=D m_0[w_1 B-m_0(B+q_1)]
       -(S m_0-Dm_1)[w_0B-m_0 q_0]=0.
\end{aligned}
\]
This uses only the live ordinary \(D\) and, in this branch, \(m_0\).

## 3. Real projection, including the false regular fibres

Let \(a=6r^2-16r+12,\ E=a-6y^2,\ N=2a+6y(2r-3)\)
as in the earlier border \(tE=N\). On \(E=0\) we have
\(r=y=3/4\); with original \(Q\), \(v=1-ty\), both exact
univariate gcds in \(t\) are 1, for the regular list \(G_i\)
and singular list \(m_0,m_1,m_2,B\).
On \(E\ne0\), compensate the known scales by using
\(Q=12(2r-3+2y)Y^2+3EY-Ny\) and
\(R=E(X-1)+Ny\) in place of \(X-v\).
Both substitutions are by a nonzero scalar on actual profiles.
The \(G_i\) bidegrees are \((10,10),(20,20),(10,10),(26,27)\).

The exact monic gcds of the three regular pair projections
from \(G_0\) on the two axes are
\[
 (r-3/4)^{16}(r^2-8r/3+2)^8 R_{30}(r),\qquad
 (y-3/4)^{16} y^{16} Y_{30}(y),
\]
with squarefree degree-30 factors. For the singular list
from \(m_0\), the monic gcds are
\((r-3/4)^4(r^2-8r/3+2)^2\) and \((y-3/4)^4 y^4\).
The \(r\) quadratic is strictly positive, since three times
it is \((3r-4)^2+2\); \(y=0\) is forbidden.
At \(r=3/4\), the direct common fibre gcds are respectively
\((y-3/4)^4\) and \((y-3/4)^2\). They violate \(E\ne0\).
These implications from finite common roots use padded
resultants and are valid through specialized degree drops.

For an exact match of the remaining boxes, the replay verifies
\(R_{30}\mid\operatorname{Res}_y(m_0,m_1)\) and that \(R_{30}\)
is coprime to \(\operatorname{lc}_y(m_0)\).
Hence every real \(R_{30}\) root has an actual common finite
complex \(y\) of \(m_0,m_1\). Its \(y\) projection has precisely
the roots of \(Y_{30}(y)(y-3/4)y\).
At 512-bit precision there are four real \(R_{30}\) roots;
for each, among all 32 disjoint complex \(y\) boxes exactly one
can contain a common zero \(m_0=m_1=0\), and it is real.
The regular system rejects all other allowed real pairs by
strict interval signs. Thus every apparent regular pair is
**exactly** the zero-pivot pair, contradicting \(m_0\ne0\).
The genuinely zero-charge case has already been rejected
by its direct scalar projections and the exceptional earliest
width check. No tiny ball was interpreted as an exact zero.

Run `python replay.py` with Python FLINT 0.9.0 and assertions
enabled. Stock Lean checks the cleared scalar identities on the
four recorded releases. Actual rooted supports and the directed
analytical checks are separate from the Lean file.
