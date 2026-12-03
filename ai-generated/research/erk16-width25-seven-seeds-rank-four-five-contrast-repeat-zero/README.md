# Five contrasts at seventh pure rank seven: repeated stages and a numerical zero

Consider an original strict explicit 25-stage ordinary order-sixteen
tableau over characteristic zero or \(103\). Assume \(f_7=7,f_8=10\),
exactly seven numerical reflected quadratic-seed labels, compensated
nonorigin blind rank four, and five numerical contrast labels of
the actual quartic generator. Then either of the following
original cases is impossible:

* there is a repeated physical contrast label;
* the original origin is dead and a true contrast has numerical
  forward clock zero on a different physical row.

The proof does not treat the dead-origin case when all five
numerical contrast labels are nonzero in forward orientation.
It is not a new stage floor.

## Actual pool support and chronology

Use rooted grades equal to size minus one. Write
\(c=A\mathbf1,\ y=1-c,\ d=2A^{\mathsf T}(yb)-y^2b\).
The [original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(f_5=5,f_6=6\), positive fifth fit rank two,
the actual degree-\((4,3)\) pair \((Q,P)\), true contrast
\(V=ybQ(y)-dP(y)\), and the original full \(E_8\) band.
The [rank-seven clock-span argument](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md)
gives \(\dim(F_7+CF_7)=8\), with physical seed-read
rank \(\min(5,s)\) for \(s\) the number of numerical
seed labels where \(Q\ne0\). Its seed kernel lies
in the dimension-four blind carrier, so \(s\ge4\).

Fourteen physical seed rows are necessary, since the
seven signed seed pools are zero. In each asserted
case the physical count is saturated: either there
are six physical contrast rows including a repeated
pair, or there are five and the additional dead
physical origin. Thus there are exactly fourteen
physical seed rows and only the five true numerical
contrast labels can receive off-seed \(yb\) contributions.
Every nonzero global pool with no net off-seed
contribution is a seed-root of \(Q\) by the pointwise
fit and zero signed \(d\)-pool. There are at most
\(7-s\le3\) such labels. The paid minimum of eight
nonzero \(yb\) pools forces equality. In particular
all five true contrast labels are nonzero pools,
including the repeated label if present, and there
are exactly three other nonzero, seed-only labels.
They exhaust the seed roots of \(Q\).

The reflected label \(1\) belongs to these eight
output-pool labels. If the original origin is seed,
purity gives \(Q(1)=0\), so it is one of the three
seed-only labels. If the origin is a contrast, this
is immediate. If it is dead and the numerical zero
is on another actual contrast row, its label \(1\)
still belongs to the same pool count. Thus the
monic hull of the eight pools is \((Y-1)D(Y)\)
where \(D\) is the monic \(Y(1-Y)\)-Jacobi polynomial
of degree seven: divide out the endpoint and use
the paid \(yb\) moments through degree six.
This proves the fixed grid without assuming the
numerical-one contrast is physically first.

## The actual reverse reads may use the endpoint

Let \(Q_0\) be the monic product on the three missing
output-pool labels (including \(1\) if it is outside
contrast). It divides \(Q\), so \(Q=Q_0L\) with
nonzero affine-or-constant \(L\).
Let \(a\) be the latest true contrast label in physical
chronology and \(b\) the previous **different** label.
Strictness and the mask \(Y-a\) on all later repeats
earn
\[
               I_{0,a}(YQ)=I_{0,a}(Y^2Q)=I_{0,b}(Y(Y-a)Q)=0
\]
by the [paid full-\(E_8\) reverse identity](../erk16-paid-physical-weak-ingress/README.md).
This step uses the original quartic/tertiary fit and
does not merge physical contrast rows.

If both \(a,b\) are internal Jacobi labels, the
[pinned all-paid fixed-grid five-label test](../erk16-width25-codim-two-positive-fit-rank/README.md)
already applies to the same nodal factor and three
scalar equations. Its hypothesis of an original
relative quotient is not needed to replay those
scalar tests once the actual ports and factor are
earned. If \(a=1\) or \(b=1\), the other is one of
the four internal contrast labels. The new replay
tests the three rows on \(Q_0,YQ_0\) for all \(140\)
endpoint-latest and \(140\) endpoint-previous
geometric choices. All have rank two both at \(103\)
in the degree-four splitting field and at split
\(1033\). The
[finite free ordered-root transfer](../erk16-width25-seven-seeds-eighth-trace-grid/README.md)
gives the characteristic-zero conclusion: the maximal
minors generate the unit ideal on the product of all
special fibres, so a lifted combination is a unit
by its multiplication determinant. This does not
require any reduction of the original tableau
or any physical-order comparison between scalar
clock values.

Run with Python and python-flint:

    python3 replay.py
