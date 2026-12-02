# The exact low-level sixth row with a new true scalar amplitude

This is a **six literal reverse row** extension of the
[degree-seven polynomial \(G\) five](../dirk14-diffuse-d2-polynomial-g-seven-rank-three-five/README.md),
on the same old two-copy bank but with changed scalar amplitude and
all original signed cardinal weights rebuilt. It is not a seventh,
actual forward restore, ordinary order-fourteen tableau, or width bound.

From the earlier construction \(m=J_7/(X-1/2)\),
\(H_5\) has the first four proper labels and the exact
first-forward null \(1/10\), and \(e=(q/H_5)\bmod m\).
The full proper scalar hull is \(\Phi=H_5(m+\Theta e)\);
all pole cardinal identities proved there transfer for every live
\(\Theta\) with distinct live scalar roots. The initial degree-seven
height \(g=p^2 Xm/(6m(p))\), \(p=1/5\), is independent of
the newly chosen amplitude.

Select the small simple root \(x_6\in(.04007,.04010)\)
of the exact earlier symmetric quartic. The factorization of
\(m(X)-m(p)\) shows \(g(x_6)=x_6/150\), exactly as at each
of the previous marked proper sites. Unlike the fixed scalar
five, now impose
\[
                         \Theta=-m(x_6)/e(x_6).
\]
The division is live, \(\Theta\in(-3.66,-3.63)10^{-12}\),
and \(x_6\) is a true root of the actual chosen tail polynomial,
not a borrowed prior clock. The five other roots of
\(m+\Theta e\) are separated real simple, in
\[
 (-.112,-.110),\quad(.2828,.2836),\quad(.7030,.7041),
       \quad(.8537,.8546),\quad(.9502,.9510).
\]
All fourteen sites are pairwise separated by \(>.003\),
their actual signed weights are individually live, and
the eleven cofactor contacts and exact scalar moments through
degree fifteen replay. The strict degree-sixteen scalar failure
is the same continuous \(J_7\) squared norm.

## The vanished marked pivot is not a failed original row

Keep the original normalized first five raw rows as in the
predecessor, but with the new signed weight diagonal.
Let \(P_5\) be the degree-at-most-three numerator interpolated
through the first four proper actual scalar defects divided
by their nonzero \(g\). The new row is the literal scalar
Vandermonde square through \(Y^5\), with targets
\(Y^{j+1}/(j+1)+g P_j\), on the six earlier and current
distinct donor coordinates (the self coordinate is included).

On *all six* actual input positions \(g(Y)=Y/150\).
Thus the scalar interpolant of the marked input \(G/b\)
does have a zero highest coefficient. One must not divide
by it. Instead the original marked inputs \(Y^jG\), \(0\le j\le3\),
are exactly the scalar inputs \(bY^{j+1}/150\) on these
donors. Their true normalized outputs relative to \(g\) are
\[
                     \frac{Y^{j+1}}{j+2}
                            +\frac{P_{j+1}(Y)}{150}.
\]
The scalar comparisons themselves pay these actual actions.
For \(j=0,1,2,3\) the output degrees are at most \(1,2,3,4\),
respectively. This explains why the sixth is an original
physical row despite the vanished hypothetical high pivot.
It leaves a true three-direction grade-nine span and no
required fourth early axis. No future grade action is assumed.

The executable rebuilds all signed weights, checks all
36 original scalar and four literal grade-action vectors,
and replays the previous original old 72/200, rank and copy
guards through the pinned predecessor. The unchanged true
first-forward null and the newly evaluated ten eligible
second-forward restore divisors are independently checked.
No future raw row or restore is constructed.

Requires Python 3, python-flint, SymPy, and the pinned
positive five predecessor with its transitive old dependencies.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
