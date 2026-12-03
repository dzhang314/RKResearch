# The nearby one-dirty F8 release gives no new dense-six source

This concerns the original one-dirty,
doubled-clean-clock opening used in the
[original free-\(\sigma\) F9](../erk12-f9-free-sigma-quadratic-projection).
The obvious nearby release of its single
dirty clock and its two repeated-row
taps does not move the true size-six
source. Separating its two late clean
clocks is incompatible with the
same genuine rank-three size-six source.
This is a statement for the **specified
physical normalized head**, not a
classification of every eight-row
dense-five bank or an ERK bound.

## 1. Original low flags and chronological rows

Normalize the first seven clocks to
\((0,\alpha,1,2,2,m,n)\), where only
the second row has nonzero quadratic
defect, \(\alpha\ne0\),
\(m\notin\{0,1,2\}\), and \(n\ne2\).
Let \(d=Ac-c^2/2\), \(V=Ad\), \(C\)
be the clock diagonal, and
\(G=Ac^3-c^4/4\).
Retain the original low words
\[
 \begin{split}
 A c^2-c^3/3&=(2\alpha/3)d+
                      (4/(3\alpha)-2)V,\\
 A V&=-(C-1)V,\qquad
 G=(\alpha^2/2)d+((2-C)/\alpha-2\alpha)V .
 \end{split}
\]
These equations describe the
one-dirty doubled-clock branch
with the genuinely calibrated
literal first four rows; no
other dirty chronology is assumed
to obey them. Their unique
first three rows after the origin
are derived by the strict moment
equations. At the fifth take
\(g=A_{5,4}\ne0\). The nonorigin
coefficients on rows \(2,3,4\)
are \((-2+6g)/\alpha,4-8g,g\).
The origin coefficient then fixes
the row sum. For rows six and
seven solve their four genuine
primitive reads \(Ac,Ac^2,G,AV\).
The row-seven parameter is its
actual strict tap \(k=A_{7,6}\);
row six has no such tap. The
four-dimensional solve at
clock \(x\) has determinant
\(3\alpha^2g(x-2)\) and all
used divisors are guarded.

The old pure flag through five is
\(\langle d,V,CV\rangle\) in
this branch. Through six it is
\[
  \langle d,V,CV,C^2V,A(CV),R\rangle,\qquad
                 R=Ac^4-c^5/5 .
\]
For the upper span, expand a
rooted tree at the root: a
size-five child is unary
and gives \(A F_5,R\);
children of size four or
three give the corresponding
clock marks of the existing
primitive defects. The other
mixed cases contain products
of a quadratic defect \(d\)
with a lower defect or an
extra polynomial clock mark.
The \(d\) coordinate is
supported at only one row
where all its marked products
remain multiples of \(d\);
\(V\) is zero there. Conversely
the displayed new vectors are
genuine unary, marked or
primitive rooted-word combinations
within size six. An eighth
truthful row through size six
extends these pure vectors by
zero. With an actual dense-five
decoder its kernel is exactly
the grade-five pure space, so
source rank three forces the
grade-six pure rank to be five.

## 2. The split clean clock forces a dead feed

On original rows 2–7 the determinant
of the six displayed grade-six
columns is exactly
\[
       -\alpha^6g k m^3(m-2)^3(m-1)^2(m-n)/40.
\]
All the nonzero factors except
\(k,m-n\) are guarded. Thus if
\(m\ne n\), any rank-three source
forces \(k=0\). In this case
the original physical rows give
\[
   ((C-2)V)_i=(\alpha/4)c_i^2(c_i-2)^2
\]
on every clean row, including
both physical rows at clock \(2\)
and the origin. This equality
does not hold at the original
dirty row, but its ordinary
weight is **zero** in the
literal row-eight readout
(the genuine pure \(d\) payment
and its sole nonzero entry).

Indeed a truthful physical
eighth row at a nonzero clock
\(\Theta\) is a genuine
ordinary order-five output from
its first seven predecessors.
It integrates the scalar quartic
\(X^2(X-2)^2\) to \(\Theta\)
and also kills the true pure
word \((C-2)V\). These two
claims contradict the displayed
original clean equality:
the continuous integral is
strictly positive on a positive
interval, and strictly negative
under reversal when \(\Theta<0\).
No positive discrete mass or
positive clock assumption was
used. Thus \(m\ne n\) is closed
on this regular branch.

## 3. The matched clock is only a gauge

When \(n=m\), \(k=0\) would
give identical original rows
six and seven, fatal to
dense-five physical rank, so
retain \(k\ne0\). The ordinary
scalar support is only
\(0,1,2,m\) by the zero dirty
mass. Its paid quartic nodal
condition forces exactly
\[
           m=\frac{\Theta(12\Theta^2-45\Theta+40)}
                    {15(\Theta-2)^2}
\]
for the original guarded
\(\Theta\ne0,2\).
On the two repeated clock
blocks \(2,2\) and \(m,m\),
let \(S\) mix each later axis
row with its earlier copy by
\((1-g,g)\) and \((1-k,k)\)
respectively, acting as identity
otherwise. It is an invertible
chronological map. The checker
verifies the actual \(V/\alpha\)
and \(A(CV)/\alpha\) transforms
from their \((\alpha,g,k)=(2/3,1,1)\)
values by \(S\), and \(S\)
commutes with the unchanged
clean marks. The dirty pure
line is unchanged. The scalar
arrays of the new dirty clock
differ only on that line.
The exact spans above therefore
transport both actual pure flags
through six, with coincident
old truthful eighth clock.

Any two such actual dense-five
decoders, after this coordinate
change, agree on the original
scalar arrays and kill the same
three pure dimensions.
These eight model/pure vectors
span the whole physical space,
so the decoders agree uniquely.
As the pure size-six space
also transports, their true
size-six source spaces
(\(X^5-Dc^5\) plus the
decoded pure size-six vectors)
are exactly the same. This
proves only gauge freedom
of \(\alpha,g,k\) here; it
does not assume equivalence
at arbitrary higher grades.
In particular changing these
nearby parameters cannot alter
the source functional used
in the [fixed-fibre ingress
obstruction](../erk12-f15-two-rough-certified-mesh-ingress-veto).

## Replay

Python 3, SymPy. The exact script
checks the actual row solves,
true grade-six determinant,
clean positivity identity,
matched-coordinate transformations
and final scalar degree-five gate.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
