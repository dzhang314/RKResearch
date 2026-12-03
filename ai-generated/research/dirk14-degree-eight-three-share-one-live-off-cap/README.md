# Three proper shares allow at most one live proper off row

This is a structural restriction on the literal
degree-eight fold with six distinct measured old
sites and seven distinct numerical new labels.
The first reverse new row is \(X=0\) and off the
old measured hull. **Exactly three proper new
labels are shared** with the old measured sites.
Thus there are three proper off labels, in addition
to the off origin. Assume a real ordinary
order-fourteen completion of this fold, with the
physical old origin \(X=1\) among the six measured
sites and all original output weights supported
as in the degree-eight transfer.
We prove two proper off rows cannot both have
nonzero physical weights. No sign assumption,
nonzero shared weight assumption, or zero-stage
deletion is made. A possible completion would
have exactly eight live pooled numerical labels, the
degree-thirteen Lobatto rule. The separate
[positive three-share local prefix and scalar attachment](../dirk14-degree-eight-three-share-local-five/README.md)
has all those off weights live, so its later rows
cannot be realized under this scope.

## Why the shared dual at grade ten has rank two

Use the actual new block and the ordinary rooted
[degree-eight transfer](../dirk14-degree-eight-seven-new-filter-transfer/README.md).
Write \(M=N^\top\) in physical reverse order,
\(D_j=M(wX^j)-wX^{j+1}/(j+1)\),
\(W_n=Z_n^\perp\), and let \(E\) be the
coordinate space on the three physical shared rows.
Then \(D_j\in W_{13-j}\) for \(j\le4\).
All \(D_0,\ldots,D_3\) lie in \(E\) from \(BP_3\)
on the four off labels. \(D_4\) has zero entry at
the first reverse origin and annihilates \(BP_2\)
on the three proper off labels, so also lies in \(E\).
Thus every proper off has the actual first five
scalar primitive comparisons.

The same \(BP_3\) evaluations give \(W_{10}\subseteq E\).
For any \(H\in W_{10}\), \(MH\in W_9\) has zero
first-origin entry by causality. It vanishes on the
three proper off rows because it annihilates \(BP_2\).
Therefore each proper off row's actual taps into
the shared three-coordinate space kill \(W_{10}\).

There is a live proper off row by the strictly positive
integral of \(X B(X)^2\) and degree-thirteen scalar
exactness. The first live proper row must be shared:
earlier live inputs at the origin do not contribute to
the first two raised scalar moments, so that row's raw
\(D_2-XD_1\) is \(wX^3/6\ne0\).
If \(W_{10}=E\), all taps from the shared rows into the
first live proper off row would be zero, making the
same primitive test fail there. Hence its rank is
at most two.
It cannot have rank one: a nonzero line from \(D_1,D_2\)
lies in \(W_{11}\), so its clock pad also lies in
\(W_{10}\). A diagonal-invariant line on distinct
numerical labels is a single coordinate, and its
live coordinate is precisely the first live proper
row. Its \(M\)-image remains in \(W_{10}\), hence
there is no tap from it to any other row.
The first *other* live proper row exists by the
off test and has both \(D_1,D_2\) zero. With the
single prior proper live tap absent, its original
primitive difference again contradicts this.
Thus \(\dim W_{10}=2\).

## No second live proper off, and exact eight-label quadrature

All proper off rows' actual restrictions into the
three shared coordinates are therefore multiples of
one raw row functional. For the first two live
proper off receivers \(y,z\), suppose both exist.
For \(p\in P_4\), the original \(y\) primitive equation
is its shared functional contribution plus origin
and self values. The original \(z\) equation has
the proportional shared functional contribution
plus its origin, \(y\), and self values. Any earlier
off coordinates of zero weight contribute zero to
these **scalar** reads, but their rows are not erased.
Use the two actual inputs
\[
           p=T(T-y)(T-z),\qquad Tp .
\]
They vanish at the origin, \(y,z\), leaving the same
prior shared functional in the two equations.
Since \(w_y,w_z\ne0\), the two receiver primitive
reads must be proportional. This requires their
determinant to be zero. In fact it is
\[
  Jp(z)J(Tp)(y)-J(Tp)(z)Jp(y)
                               =-y^3z^3(y-z)^3/120 .
\]
All three factors are live by the actual proper
and distinct clock guards. The second live proper
off receiver is impossible.

Thus there is exactly one live proper off site.
The total weighted numerical support consists of
at most the six old measured labels (pooling their
shared contributions), the origin, and that one
proper off. If it has at most six live labels,
the square of their hull has degree at most twelve
and gives a positive integral with zero weighted
read. If it has seven and includes \(0\) or \(1\),
use respectively \(X\) or \(1-X\) times the square
of the other six labels' hull; this has degree
thirteen and the same contradiction. Seven live
labels with neither endpoint are impossible by
count, since there are only five nonendpoint old
sites and one live proper off.
So all eight numerical slots must be live, including
both endpoints and all old **pooled** masses.

Their monic hull has the form \(X(X-1)P_6\).
Testing its first six scalar moments gives
\(\int_0^1 X(1-X)P_6 X^j\,dX=0\) for \(0\le j\le5\).
By positivity this is exactly the monic shifted
Jacobi \(J_6\) of weight \(X(1-X)\).
The six proper sites, in particular the three
proper shared labels and the unique live proper
off, are distinct roots of this actual polynomial.
The two other proper off coordinates are still
physical rows, with zero individual weights.
This is a scalar/chronology reduction, not yet a
completion or an exclusion of all its Lobatto
cases, and it makes no claim outside the stated
three-proper-share geometry.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
