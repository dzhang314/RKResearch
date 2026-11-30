# Two specific paired-scalar poles fail the original seventh read

This is an independent antidote to false numerical common roots in the
degree-nine formulation of the
[moving paired-cofactor chart](../dirk14-boole-quadratic-alias-polynomial-cofactor/README.md).
With the original quadratic cofactor \(U=1+X^2\), it verifies **two
specific** lower-height pole pairs where both \(L(x)\) and \(T(x)\)
are zero. The cleared height law therefore becomes \(0=0\), not
a true read. Both pairs are rigorously rejected even if the actual new
height is freed. There is no exhaustion of other polar fibers,
different cofactors, or the entire moving chart.

At a common zero the identity \(K=QT-\pi L\) makes \(x\)
a repaired root regardless of \(Q(x)\). Its physical height
would be \(h=p(x)U(x)/Q(x)\), not automatically a cancelled value
of \(xU(x)T(x)/L(x)\). A simple root requires
\(Q(x)T'(x)-\pi(x)L'(x)\ne0\). With \(\pi,T',L',h\)
and the site live, the forbidden double height is precisely
\(xU(x)T'(x)/L'(x)\). Neither obstruction below comes from
that double height.

Let \(H_j\) be the true six-donor height interpolants, \(M\)
their monic hull, \(e=[X^5]H_0\) and
\(u=[X^4]H_0+e\sum_i x_i\). Then
\(XH_0-H_1=eM\) and \(X^2H_0-H_2=(eX+u)M\).
The three actual marked laws are \(d(x^j h-H_j)=A_j(h)\),
with \(A_j\) affine in \(h\) and fixed by the six literal
scalar inputs. Their first contrast gives the live pivot
\(d=(A_1-x A_0)/(eM)\). Their second contrast
\(A_2-x^2 A_0=(ex+u)M d\) is affine in \(h\). Its
nonzero slope forces a unique possible height. Substitution
in the uncontrasted first read gives a strictly nonzero
residual on both exact pole pairs:

- \(E\approx-.5491503824, x\approx.9575300079\):
  forced height \(.1325874414\), remaining defect
  \(+.0025447085\).
- \(E\approx-.4538891411, x\approx.6299510848\):
  forced height \(.0327712920\), remaining defect
  \(-.0021224050\).

The replay isolates each actual \(T\)-root and certifies
the appropriate sixth-row branch and simple zero of
\(L(x)\) in the displayed \(E\) bracket. It then guards all
pivots and the distance of each forced height from the
forbidden double height. It uses no near-zero common
cleared-residual test for physical compatibility.

## Replay

With SymPy and python-flint:

    python3 -B replay.py
    sha256sum -c SHA256SUMS
