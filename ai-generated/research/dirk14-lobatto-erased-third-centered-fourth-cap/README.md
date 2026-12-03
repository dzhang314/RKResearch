# A literal third-proper erasure fails an independent fourth centered read

This is a standalone early-row obstruction; it does not
assume an old bank or a square for the missing coefficient.
Let \(M\) be a real lower triangular matrix in its actual
chronology, \(X\) the diagonal of scalar clocks, and \(w\)
its scalar input vector. Its first five physical rows are
\(0,s,t,z,v\), in that order, where \(s,t,z,v\) are distinct
proper Lobatto sites from \(\{1\}\cup\{\text{six roots of }J_6\}\)
on \([0,1]\). Here \(J_6\) is shifted Jacobi for \(X(1-X)\).
The literal weights at \(0,s,t,v\) are nonzero, but \(w_z=0\).
The primitive defects and two true marked reads are
\[
 D_j=M(wX^j)-wX^{j+1}/(j+1),\qquad
 H=D_2,\qquad G=MH,\qquad U=M(XH).
\]
Powers in vectors are componentwise. Suppose \(D_0,D_1\)
vanish at these proper rows, all four proper \(H\) entries
are live, and on them the actual vectors satisfy
\[
   D_3=H k_3(X),\quad G=H g(X),\quad
   D_4=H k_4(X),\quad U=H u(X),
   \qquad \deg k_3,\deg g\le1,\quad \deg k_4,\deg u\le2 .
\]
These hypotheses are incompatible. Individual nonzero
weights may have either sign; later rows are not read.

## Calibrating the actual first three proper rows

Divide the clock and \(M\) by the nonzero \(s\); this scales
each \(D_j\) by \(s^{-(j+1)}\) and preserves the degree
hypotheses. In this calculation the first proper clock
is \(1\) and the others are denoted \(t,z,v\) in scaled
units. Write \(J_x P=\int_0^x P(X)\,dX\), and
\(A_{x,y}=M_{x,y} w_y/w_x\) for live receiving and live
donor rows only. Put \(h_x=H_x/w_x\) at live sites.
At the origin \(H_0=0\) by lower triangularity and
its zero clock. At the first proper row the original
\(D_0,D_1\) fix the trapezoid. Therefore \(h_1=1/6\),
\(k_3(1)=3/2,\ k_4(1)=9/5,\ g(1)=u(1)=1/2\).

At \(t\), the actual live donors are \(0,1,t\). The
unique degree-two cardinal row with excess \(h_t\)
sets every scalar tap. Its donor cubic
\(P=X(X-1)(X-t)\) makes
\[
       k_3(t)=1+t-J_tP/h_t .
\]
At the **physical erased** row \(z\) the weighted
scalar donors are the same three sites, with no
weighted self. Define the actual normalized raw taps
\(\alpha_y=M_{z,y}w_y/H_z\) for \(y=0,1,t\).
Their moments on \(1,X,X^2\) are \(0,0,1\),
so \(\alpha_y=[X^2]L_y^{(0,1,t)}\) for the
ordinary degree-two cardinal. Their higher terms
on the same three literal sites give
\(k_3(z)=1+t,\ k_4(z)=1+t+t^2\). Consequently
the affine cubic law fixes \(h_t\) via the
**original** scalar equation
\[
        12(t-\tfrac12)(z-t)h_t=t^3(2-t)(z-1).
\]
The replay verifies that both the displayed scalar
pivot and its right-hand side are live for every
physical clock assignment.

Now the \(t\) row is determined; its true \(k_4(t),g(t),u(t)\)
are obtained by directly reading \(X^4,H,XH\) at its original
taps. In particular \(g(z)\) is the affine
interpolation of \(g(1),g(t)\).
The erased self \(\mu=M_{zz}\) is **not dropped**:
from \(G_z/H_z=g(z)\) it is
\[
      \mu=g(z)-\sum_{y=0,1,t}\alpha_y h_y .
\]
Its actual centered read is therefore
\[
      u(z)=\sum_{y=0,1,t}\alpha_y y h_y+z\mu.
\]
The affine \(k_3,g\) and quadratic \(k_4,u\) are now
all calibrated from true earlier physical reads.
No division by \(w_z\) occurs.

## The fourth scalar pivot and actual erased-tap elimination

At \(v\) the live scalar donors are \(0,1,t,v\).
The true quartic hull \(Q=X(X-1)(X-t)(X-v)\) yields
\[
 \bigl([X^2]Q+[X^3]Q\,k_3(v)+k_4(v)\bigr)h_v=-J_vQ.
\]
Its coefficient and primitive are both live in
every actual clock assignment. With this unique
\(h_v\), the scalar taps on the four live donors
are the degree-three cardinal rule with original
defects \(h_v,\ k_3(v)h_v\). This does not set the
literal erased donor tap.

Writing \(\xi=M_{v,z}H_z/w_v\), the two **original**
weighted marked actions at \(v\), divided by \(w_v\),
are
\[
       \sum_{y=0,1,t,v} A_{v,y}h_y+\xi,\qquad
       \sum_{y=0,1,t,v} A_{v,y}y h_y+z\xi .
\]
Subtract \(z\) times the first from the second.
Every actual erased tap cancels, so the still
necessary independent read is
\[
       \sum_{y=0,1,t,v} A_{v,y}(y-z)h_y
                   = h_v\,[u(v)-z g(v)].
\]
This is the residual checked by the replay. It is
not an extra scalar moment of the same coefficient.

## Exact finite-to-real transfer

The monic \(J_6\) splits at 1237 into six distinct
residues, none 0 or 1. Enumerate all
\(7\cdot6\cdot5\cdot4=840\) ordered distinct proper
heads, including erased endpoint \(1\).
Every live-cardinal divisor, both original scalar
solve pivots and their nonzero right-hand sides,
both unknown heights as solved from those pivots,
and the final independent centered residual are
nonzero in every residue assignment.

To transfer, adjoin each successive root of the
residual monic sextic to \(\mathbb Z_{(1237)}\).
The resulting ordered-root algebra is finite free;
modulo the prime it is the product indexed by the
distinct ordered residue roots. The arithmetic
nonzero tests on all factors give multiplication
determinants that are units over the local base
and hence over \(\mathbb Q\). Thus every division
used in obtaining the residual is legitimate
at every real root assignment, and the residual
itself cannot be zero there. A hypothetical
real matrix need not have entries reducible at
the prime: the original equations already force
all expressions being tested to be these rational
functions of the clocks alone.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
