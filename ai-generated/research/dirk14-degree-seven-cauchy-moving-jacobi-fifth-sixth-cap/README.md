# No sixth physical row after the selected signed Jacobi five-row head

The [exact five-row construction](../dirk14-degree-seven-cauchy-moving-jacobi-fifth/README.md)
remains a genuine partial construction. This is a **separate
non-extension** within its sole shared-\(s\), seven-off,
distinct-clock flag, fixing its three first proper off clocks
\(x,z,t\) but *not* its three remaining scalar filler clocks
or its signed Gaussian atom amplitude.
No general width bound or exclusion of other first-three
solutions of the fifth determinant is asserted.

Keep the \(0,s,x,z,t\) physical chronology, true local
\(H=D_2\) at \(s\), and the attained proper flag whose
grades nine and eight have respective raw bases
\(H,G,XG\) and \(H,G,XG,X^2G\), with \(G=MH\).
Use the original actual scalar density \(X B Q_6\) as
in the preceding construction. For any allowed fillers
and nonzero atom amplitude, the signed Gaussian cardinal
identity makes the actual \(G/w\) on every proper off
clock \(y\) a common nonzero multiple of
\(F(y)=y C(y)\), where \(C\) is the three missing
Jacobi sites' hull. The multiplier can change; the
following necessary ratios do not. The true off
weights and the grade-ten cofactor are live at every
proper off clock.

## Literal marked fourth proper receiver

At any proper off row, the true \(D_3/G\) is constant
and \(D_4/G,MG/G\) are affine in the output clock.
The input \(G/w\) differs from a common multiple of
\(F\) only at the shared \(s\), where its correction
reads a constant times the true \(G\) by the single
\(H\)-tap. Thus the true \(MG/G\) test requires
\(J F/F\) to equal one affine polynomial \(l_0+l_1X\)
on all proper off receivers, \(J\) being primitive
from zero. The previous packet earns this same ratio on the first three proper
off clocks \(x,z,t\).

Write
\[
 P(X)=J F(X)/X-(l_0+l_1X)C(X).
\]
It is a quartic, with leading coefficient in
\((.85,.86)\), and already has the three distinct
roots \(x,z,t\). A separated sixth clock can only be
the fourth root, determined by the sum of roots. The
true value lies in \((.11446386555,.11446386556)\).
Its comparisons with the original three proper clocks
and the three missing Jacobi sites are all strictly
nonpolar.

## Two actual grade-eight differences at that clock

If \(v\) is this candidate, take the degree-five
scalar input
\[
                   L(X)=X(X-x)(X-z)(X-t)(X-v).
\]
On the first four proper off rows it vanishes on all
actual donors except the shared \(s\), including the
respective actual self. Dividing the genuine scalar
formula by \(G/w\), the shared contribution is a
constant. The \(D_3/G,D_4/G,D_5/G\) terms have degrees
at most zero, one and two. Therefore the values of
\(J L/F\) at \(x,z,t,v\) must be quadratic. This is the
true \(D_5\) test, not the degree-five input itself
being a free condition.

Likewise the literal input \(XG/w\) agrees with a
multiple of \(X F\) except at \(s\), whose single
contribution is constant after division by \(G/w\).
The genuine \(M(XG)\) grade requires \(J(X F)/F\)
on \(x,z,t,v\) to be quadratic, since the other three
defect terms already have degree at most two.

The exact outward replay derives \(v\) from the first
three roots, then subtracts the original quadratic
interpolants at \(x,z,t\). The two resulting differences
satisfy the strict disjoint-from-zero bounds
\[
  0.07388000865<D_5^{\rm test}<0.07388000867,
  \qquad
  -0.18070867489<M(XG)^{\rm test}<-0.18070867487 .
\]
Either suffices. The calculation never uses the
value of the fifth self or an unproved future
scalar receiver. Thus reassignment or movement
of the filler alone cannot supply this sixth row.
The exact five-row endpoint and its separate
signed scalar rule remain unchanged.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
