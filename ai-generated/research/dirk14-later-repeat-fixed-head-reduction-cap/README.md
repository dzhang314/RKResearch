# Fixed later-repeat head cannot delete one scalar filler

The [later-repeat width-21 construction](../dirk14-later-repeat-real21/README.md)
uses the genuinely different physical chronology $0,1,r,u,1,z,\ldots$.
Here keep its guarded normalized head $r=1/2,z=-1/3,w=-1/12$,
including its quadratic choices through the first high row,
but permit **both** genuine second-high quadratic branches.
There is no width-20 completion of this retained head by the
regular nine-contact cubic-density mechanism. This remains true
for any nonzero real reflected scale and third-high amplitude,
regardless of the last numerical root allocation to old/new.
Moving the actual head, changing the support/model, and singular
collisions are not covered.

## Exact peeled test

For the eight distinct proper assigned normalized labels $Y_i$
before the last prescribed third-high label, let $L_8$ be their
monic hull. Set
\[
 d_i=Y_i U_0(Y_i)/(h_i L_8'(Y_i)),\qquad
 F_j(s)=\sum_i d_i P_j^{(1,1)}(2sY_i-1).
\]
The pooled $h$ at the repeated label is its true mean; every
division is guarded on the original later-repeat head and on
each of the two second-high choices. In the putative cubic
density test, multiply any degree-at-most-seven test polynomial
by $X-sY_9$. The ninth contact disappears and the other
eight divisor factors cancel. This is the exact
[peeling identity](../dirk14-twenty-fixed-head-scalar-obstruction/README.md#peel-the-last-paid-contact),
independent of chronological placement of the earlier repeat:
a width-20 rule would require $F_5(s)=F_6(s)=F_7(s)=0$.
This also excludes the regular zero-mass-filler deletion via
the [exact cardinal cancellation](../dirk14-twenty-scalar-filler-deletion/README.md).
No division by a physical zero weight is taken.

The exact $F_5,F_6$ have degrees 5 and 6 on both branches.
After dividing each polynomial by the strictly positive
absolute value of its own leading coefficient, the literal
$11\times11$ Sylvester matrix has strictly positive determinant,
in $(6455,6456)$ on the negative second-high radical orientation
and $(3666484,3666485)$ on the positive one. The outward replay
constructs all coefficients from the original algebraic
radicals and verifies these strict bounds, so the exact
determinants are nonzero. Thus no common scale, real or
complex, exists even before the third true high row is tested.

## Independent chronology limitation on merging the physical pair

This is separate from degree-three scalar deletion. In the
later-repeat witness both intervening proper rows have nonzero
$h$. In the fitted reverse matrix their $g$-read is
$\widehat A g=h$ at those rows; the only earlier nonzero
$g$ donor is the first copy of 1. Each therefore taps that
first physical copy nontrivially. The returning row's actual
$\widehat A Y=1/2$ and $\widehat A Y^2=1/3-1/6=1/6$
are different. As $Y=Y^2$ on the origin and both pair copies,
the returning row must tap at least one intervening row
nontrivially. Merging the pair by the original signed weighted
average (both shares equal and live) leaves a directed 2-cycle
with that intervening row. At most one of the two original
pair entries in either direction was present, so no cancellation
hides either map. The one-column restoration changes only the
last reverse row and neither of these directions. Hence no
permutation makes that literally merged matrix triangular.
This is a statement about those entries, not an assertion
that arbitrary profile-changing repairs are impossible.

## Replay

With SymPy and python-flint, and the pinned predecessor sources:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```

Only the exact Sylvester arithmetic and its guards are run
here. The independently verified order-fourteen result remains
a 21-stage theorem.
