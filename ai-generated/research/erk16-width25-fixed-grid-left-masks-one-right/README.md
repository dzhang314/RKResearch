# Fixed eight-pool grid: one right primitive and true left masks

Let \(K\) have characteristic zero or \(103\). Let \(B\)
be the monic degree-seven polynomial orthogonal to degrees
zero through six for \(Y(1-Y)\) on \([0,1]\). Suppose the
set \(\Xi\) consists of \(1\) and the seven distinct
roots of \(B\), all avoiding \(0,1\) except for the
appended \(1\). The primitives below are coefficientwise.
This is a scalar certificate, not on its own a tableau
theorem or an all-paid characteristic assertion.

Choose \((d,v)\) with \(d=3,\ 5\le v\le8\) or
\(d=4,\ 4\le v\le7\). Let \(S\subseteq\Xi\) contain
\(v\) distinct true contrast labels and let
\[
         G(Y)=\prod_{\alpha\in\Xi\setminus S}(Y-\alpha),
         \qquad Q=G C,\qquad \deg C\le d-(8-v).
\]
Write \(k=d-(8-v)+1\), the number of coefficients in \(C\).
The following \(k\) equations have only the zero solution:

* In all cases take \(I_{0,a}(YQ)=0\), where \(a\in
  S\setminus\{1\}\). If \(k=1\) there are no other
  tests and no left-stop premise.
* If \(k>1\) and \(1\notin S\), take the \(k-1\)
  left primitives \(I_{u,1}(Y^j Q)=0\)
  for \(0\le j<k-1\), with \(u\in S\setminus\{a\}\).
* If \(k>1\) and \(1\in S\), take the \(k-1\)
  masked left primitives \(I_{u,1}((Y-1)Y^jQ)=0\)
  for \(0\le j<k-1\) when \(k\le3\), with
  \(u\in S\setminus\{1,a\}\).
  When \(k=4\), keep \(j=0,1\) only and take
  the additional left primitive
  \(I_{v',1}((Y-1)(Y-u)Q)=0\), with
  \(v'\in S\setminus\{1,a,u\}\).

In a physical application \(u\) is the first actual
contrast, or the first after the origin when \(1\in S\).
The additional \(v'\), if used, is the second actual
nonorigin contrast. The finite check itself does not
use numerical ordering. The sole right test has no
clock multiplier other than the displayed weight \(Y\).

## Exact determinant replay and transfer

The basis for \(Q\) is \(G,YG,\ldots,Y^{k-1}G\).
Evaluate the listed linear forms on this actual
basis, in the extension of degree four over
\(\mathbf F_{103}\). The script constructs the
monic grid from the seventh derivative of
\([Y(1-Y)]^8\) after division by \(Y(1-Y)\).
It separately checks the original rational
polynomial's seven orthogonality identities,
good reduction, seven simple roots, and
avoidance of both endpoints. Every unordered
contrast set and every permissible **ordered**
choice of internal receivers is tested; the
fifteen expected transcript counts sum to 3,934.
All square matrices have full rank in the
actual splitting field. The explicit field
zero comparisons and elimination are exact.

This proves the characteristic-\(103\) statement
over any such field since a possible choice of
roots embeds in the same splitting field over
the prime field, up to conjugacy. For
characteristic zero, any chosen algebraic nodes
live in the splitting field of the monic rational
\(B\). The coefficients are integral at \(103\).
At a place above \(103\), its roots reduce without
collision and still avoid \(0,1\), by the checked
square-free reduction and endpoint values.
All matrix entries are polynomial expressions
in those nodes with only paid primitive
denominators (units at \(103\)). Thus a zero
determinant in characteristic zero would give a
zero determinant on one of the explicitly checked
ordered reduced grids. No transfer of unknown
stage entries or free clocks is needed.

Run with Python and the python-flint package:

    PYTHONDONTWRITEBYTECODE=1 python -B replay.py

The actual use of forward masks still requires their
separate physical blind compensation and chronology.
