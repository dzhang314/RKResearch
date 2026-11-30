# Two high marks force a degree-six Jacobi locus on the old copies

This is a necessary-condition theorem for the shared-origin
simple-pole marker chart. It holds irrespective of which early
causal rows were selected and does not assume a square low input
pivot. It rules out all exterior-copy geometries in this chart,
and all tenth copy choices in the fixed r=2 old sextic family.
Neither assertion is a general DIRK width bound.

There are five distinct old scalar sites, including 0,1 in the
reflected clock, with monic hull B. Ten new physical sites share
the old 0 and supply nine other distinct proper values disjoint
from all old, with hull L. The signed scalar weights are exact
through degree thirteen on the fourteen distinct values. All
new weights are live. Take g=G/b_new with g=0 at the new origin
and G=Q_1/[B L'] on the nine proper sites, where Q_1 is of degree
at most one and every proper value is live.

The assumptions on the actual normalized reverse action Ahat
are the true low reads Ahat p=Jp+g T(p) for degree p<=5 and
Ahat(g r)=g R(r) for degree r<=3, where J is primitive from
zero and deg T(p),deg R(r)<=4. The two high tests concern the
actual Ahat X^6-X^7/7 and Ahat(g X^4): both must have weighted
annihilation against B and X B. These are exactly the four
remaining high scalar equations of the specified degree-six
simple-pole fold; nothing below assumes a successful full tail.

## A necessary old-only functional rank condition

Pair scalar inputs p in X P_5 with marked inputs g r,
r in P_4, on all nine proper labels, requiring p+g r=0.
There are eleven coefficients and nine equations. The
origin also satisfies the relation. The resulting space
has dimension at least two and injects into p, since
r alone cannot vanish at nine live marked labels.

For every such relation, true scalar exactness and
cofactor cancellation give

    integral B p P_2=0.

Indeed the scalar degree is at most 6+5+2=13, and
the cofactor numerator degree is at most 1+4+2=7
on nine labels. Apply the actual action to the relation
and test against the signed weighted B P_1. On p use
the low scalar law for its degree-five part, and the
first high test for its degree-six part. The latter
matches the primitive X^7/7 by scalar exactness of degree
at most thirteen. On g r use the low marked law for
degree at most three and the second high test for
degree four. All low g outputs disappear by the same
cardinal cancellation. Therefore

    integral B Jp P_1=0.

The real map on X P_5 to these three plus two functionals
has a kernel of dimension at least two, hence rank at most
four. This proof uses no assumption on the rank of the
combined P_5+g P_3 input space and works also across
signed old clocks and singular scalar pivots.

## Two explicit Jacobi equations of the old sites

Let J6 be the monic degree-six polynomial orthogonal to
P_5 for the positive measure X^2 dX on [0,1]. Rank at
most four means a nontrivial pair q in P_2 and r in P_1
satisfies integral B(q p+r Jp)=0 for all p in X P_5.
By integration by parts, S=B r-(Bq)' is orthogonal to
X^2 P_5; the endpoints vanish since B(0)=B(1)=0.
Its degree is at most six. If S=0, evaluating at the
five simple roots of B gives q=0, then r=0, impossible.
Thus S is a nonzero multiple of J6.

At each old root beta of B, its q value divided by that
nonzero scale is -J6(beta)/B'(beta). These five values
interpolate to degree at most two exactly when their two
highest cardinal coefficients vanish, equivalently

    sum_beta J6(beta) / B'(beta)^2 = 0,
    sum_beta beta J6(beta) / B'(beta)^2 = 0.

Conversely these equations give q of degree at most two;
then J6+(Bq)' is divisible by B with quotient degree at
most one, supplying r. Thus this is an exact old-only
rank-drop criterion, not two separate fitted tests.

All six roots of J6 are simple in (0,1), by positivity
and the elementary orthogonal-polynomial sign-change
argument. It is monic of even degree, so J6(beta)>0
whenever beta is exterior to (0,1), including both
endpoints. Therefore no old hull with every old site
outside (0,1) can pass even the first Jacobi equation.
This obstruction does not require the old hull B itself
to have a fixed orientation sign.

## The entire r=2 sextic branch with free tenth copy

For the specific degree-six eight-plus-two old family
the first four reflected evaluation clocks are
0,1,-1,1-s with s a root of the irreducible sextic

    2112 s^6-19008 s^5+61860 s^4-88641 s^3+53130 s^2-5376 s-4088.

Allow the fifth old reflected clock Y to vary arbitrarily.
For the matrix on columns X^1,...,X^6 use moment rows

    integral B X^(k+j),                  j=0,1,2,
    integral B X^(k+j+1)/(k+1),          j=0,1.

Take the 5-by-5 minors with column indices 1,2,3,4,5
and 1,2,3,4,6. The replay computes both exact degree-five
polynomials in Y over Q(s) by interpolation on six rational
points (the entries are affine in Y). Their gcd is 1.
Hence they cannot vanish together at any Y. This identity
also holds under each field embedding of s, so either
sextic branch or a sign-changing tenth clock alone
cannot avoid the two-high-test obstruction.

Replay with Python and SymPy:

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
