# Fixed-weight Jacobi gates for moving a literal old-copy overlap

This is a scalar reduction for the
[shared-copy 8+12 fold](../dirk14-eight-old-literal-copy-overlap-seven/README.md),
not an ordinary order claim. It separates scalar fitting
from the original causal reads. In particular these fixed
Jacobi gates avoid treating a pole of the signed moving
Gram as a possible solution.

Use reflected \(X=sY\) with nonzero \(s\), old reflected
copies \(1,s,x_{\rm old}\), new reflected terminal \(0\),
and one genuine new/old overlap at \(X=s\).
The other ten proper new labels have no overlaps.
Let \(p\) of them, \(7\le p\le10\), be prescribed
by actual causal rows, of normalized labels \(Y_i\)
and supported nonzero amplitudes \(h_i\), with monic
normalized hull \(L_Y\). An affine \(U(Y)\) is already
specified by the causal requirements and is nonzero
at all assigned labels.

We seek the 14 distinct scalar labels of the fold,
with signed cardinal-integral weights and the stated
barycentric amplitude shape off the overlap.
Write \(X_i=sY_i\), \(L_X\) for their monic hull, and
\[
 m_j=\sum_i\frac{-Y_i^{j+1}U(Y_i)}{h_iL_Y'(Y_i)},
 \qquad 0\le j\le p-1 .
\]
There are \(11-p\) as-yet-unassigned scalar roots,
including \(x_{\rm old}\); they make the density \(T\)
of degree at most \(11-p\). To fit the scalar weights
the necessary moments are
\[
 \int_0^1 X(1-X)(X-s)T(X)X^j\,dX
                         =s^{j+2-p}m_j\quad(0\le j<p).
\]
Indeed the degree-fourteen monic scalar hull is
\(\Omega=X(X-1)(X-s)L_XT/\gamma\) where \(\gamma\)
is the leading coefficient of \(T\). Testing each
cardinal \(L_X/(X-X_i)\) says exactly that the actual
cofactor integral is \(X_i U(Y_i)/(\gamma h_i)\),
and these \(p\) tests span \(P_{p-1}\). The \(s\)
power follows from \(L_X'(X_i)=s^{p-1}L_Y'(Y_i)\).
No free barycentric mass enters at 14 distinct sites.

## Equivalent fixed positive Gram formulation

Absorb the fixed old overlap into the density and scale:
\[
              P_s(X)=s^{p-2}(X-s)T(X),\qquad d=12-p.
\]
For the fixed positive weight \(W_0=X(1-X)\), its
desired moments are simply
\[
   \int_0^1 W_0 P_s X^j=s^j m_j,\quad 0\le j<p,
                \qquad P_s\in P_d,\quad P_s(s)=0 .
\]
Use shifted \(J_j(X)=P_j^{(1,1)}(2X-1)\), with
\(n_j=\int_0^1 W_0 J_j^2>0\), and put
\[
       F_j(s)=\sum_{k=0}^j [X^k]J_j\,m_k s^k .
\]
Because \(d\le p-1\), the polynomials \(J_0,\ldots,J_{p-1}\)
test exactly the full moment space. The scalar moment
system is equivalent to
\[
  F_{d+1}(s)=\cdots=F_{p-1}(s)=0,\qquad
             \sum_{j=0}^{d}\frac{F_j(s)}{n_j}J_j(s)=0 .
\]
For necessity, the higher weighted Jacobi moments of a
degree-at-most-\(d\) density vanish. The lower ones
uniquely give \(P_s=\sum_{j=0}^{d}F_j(s)J_j/n_j\);
its exact value at \(s\) is zero. For sufficiency, the
same expression has all required weighted moments and
the value condition gives a **literal factor** \(X-s\).
Divide by \(s^{p-2}(X-s)\) to recover \(T\).
No Gram inversion depending on \(s\) is used.

At seven contacts the two exact scale tests are
\(F_6(s)=0\), of degree at most six, and the displayed
value at \(s\), of degree at most ten. At nine
contacts the five higher Jacobi tests \(F_4,\dots,F_8\)
are joined by the one old-overlap value test.
When chronological contacts and \(U\) move, these are
still true equations in their actual real, guarded
amplitudes; a root of just a selected moment is not
an attachment. To get literal live scalar geometry,
one still needs the nonzero leading coefficient,
all required simple real filler roots, nonzero physical
cofactor weights, and original old-bank/restore guards.
The reduction neither supplies those nor pays any of
the remaining causal rows.
