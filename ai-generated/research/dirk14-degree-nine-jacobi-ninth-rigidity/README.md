# At proper zeros of any nontrivial eighth-order stage defect, zeros of a ninth-order stage defect propagate

Continue in the real, disjoint, live-origin, degree-nine \(14+6\) chart of the [stage-polynomial theorem](../dirk14-degree-nine-six-new-jacobi-obstruction/README.md). The hypothesis is a genuine order-fourteen completion. Assume the old measured stage at \(X=1\) is the first old row with zero \(c\) and zero row. At the twelve nonzero reflected clocks the theorem models every stage profile through size eleven by a polynomial of degree at most its size minus one. (The twelve include the site \(X=1\); hereafter *proper* means \(X\notin\{0,1\}\).)

For a tree \(t\) of size \(n>1\), subtract its continuous stage profile \(n(1-X)^{n-1}/t!\) from this polynomial. Call the resulting polynomial \(U\). Ordinary order makes its scalar moments with \(X^j\) vanish for \(1\le j\le14-n\), by leaf-padding the original elementary weight. The site \(X=0\) is killed by these powers, so exactness of scalar quadrature (maximum degree \(j+n-1\le13\)) gives
\[
 U(X)=(1-X)V(X),\quad \deg V\le n-2,\qquad
 \int_0^1 X(1-X)V(X)q(X)\,dX=0\quad(\deg q\le13-n).
 \tag{1}
\]
The factor \(1-X\) follows from the original row at \(X=1\). Equation (1) extends linearly to homogeneous combinations.

Let \(J_k\) denote the shifted \((1,1)\)-Jacobi polynomial of degree \(k\). At \(n=8\), \(V\) is a multiple of \(J_6\). At \(n=9\) its space is precisely
\[
 \operatorname{span}\{J_5,\ J_6,\ XJ_6\}.
 \tag{2}
\]
These three polynomials have distinct degrees, are all orthogonal to \(P_4\) for the positive weight \(X(1-X)\), and their dimension equals \(8-5=3\). This proof needs no convention for the Jacobi recurrence.

If any size-eight stage defect is nonzero on a nonzero reflected site, its proper zero sites are roots of \(J_6\). On that set every single ninth-order stage defect equals \(\lambda(1-X)J_5(X)\), for a constant depending on the ninth-order defect, not the site. Since \(J_5,J_6\) are coprime, either it vanishes at all those proper sites, or at none. This condition on the old rows is independent of all the later new coordinates. It is also stronger than testing whether two eighth-order defect ratios agree.

**Application to inlet design.** For \(\rho_k=A\mathbf c^{\odot k}-\mathbf c^{\odot(k+1)}/(k+1)\), physical row 8 of the [radical-clock inlet](../dirk14-fourteen-old-degree-nine-seven-measured/README.md) has \(\rho_6=0\) by its true order-seven quadrature action, while \(\rho_7\in(-1.87,-1.84)10^{-6}\) on both embeddings. Physical row 10 has strictly nonzero \(\rho_6\). Therefore **no subsequently measured proper row can have both \(\rho_6=0\) and \(\rho_7=0\)** in this chart, even after moving any rows after physical row 10. In particular merely repairing the size-eight ratio at row 11 and retaining the literal appended rows' full \(P_7\) or \(P_8\) primitive targets cannot give order fourteen. To attempt such a completion, a new measured row with zero sixth defect needs a nonzero seventh defect determined already at row 8 by (2). This is conditional on the disjoint single-origin chart; it is not an unrestricted DIRK stage bound.

With all thirteen individual scalar masses nonzero there is also a simple count. The node set cannot contain five of the six roots of \(J_6\): since it already contains 0 and 1, its monic thirteen-site hull is \(X(X-1)P_5 Q_6\), with \(P_5\) the five-root product. Its integral is zero by scalar degree thirteen. The six-point Gaussian rule for \(X(1-X)\) applied to \(P_5Q_6\) (degree eleven) then forces \(Q_6\) to vanish at the missing Gaussian site. All eight Gauss–Lobatto nodes would consequently be present and give an exact degree-thirteen rule. Uniqueness through degree twelve on the thirteen distinct sites would force the remaining five individual weights to be zero. Hence at most four proper sites can be zeros of a nontrivial size-eight defect in this all-live chart.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
