# A quintic on the fixed beta grid cannot have a nonzero root with its own right stop

Let \(\mathcal B\) consist of \(1\) and the seven roots of the monic
degree-seven Jacobi polynomial for weight \(Y(1-Y)\).
Work over a field of characteristic zero or \(103\).
Choose a missing triple \(M\subset\mathcal B\), put
\(G(Y)=\prod_{m\in M}(Y-m)\), and take distinct internal
grid nodes \(u,a\notin M\).
There is no nonzero polynomial \(C\) of degree at most
two and no nonzero scalar \(\xi\) satisfying
\[
 I_{u,1}((1-Y)GC)=I_{0,a}(YGC)=0,\qquad
               C(\xi)=I_{0,\xi}(YGC)=0 .                     \tag{1}
\]
The integrals are formal. The extra mark \(\xi\) is a
root of the free quadratic, not a prescribed grid node;
the test permits any nonzero \(\xi\), including collisions.
This is a scalar exclusion and does not by itself pay any
original physical right stop.

The two fixed outer linear rows on \(1,Y,Y^2\) have
a polynomial cofactor vector \(C^\sharp\) in the marked grid
algebra. In the actual finite checks this vector is nonzero,
and its highest coefficient is nonzero as well. In any
characteristic-zero lift at the chosen good place the same
coefficient is a unit, so the actual outer-fit line is
represented by \(C^\sharp\).
Divide the formal endpoint polynomial
\(I_{0,Z}(YG(Y)C^\sharp(Y))\) by \(Z^2\), an exact
division from the explicit integrand \(Y\)-factor.
Because the original \(\xi\ne0\), the final two
conditions of (1) require a common zero of \(C^\sharp\)
and the divided endpoint polynomial.

The replay constructs the normalized beta Jacobi grid
over the rationals, checks its defining moments and its
coefficientwise reduction, and enumerates all 840 ordered
choices of \(M,u,a\) over the degree-four splitting field
at \(103\). Every cofactor has full degree two and every
univariate gcd is one. This checks all geometric cases,
including eventual specialization of \(\xi\) to \(0\)
in the **divided** endpoint equations; no common factor
is discarded by imposing an extra guard after reduction.

For characteristic zero the grid marks are algebraic,
integral at \(103\), and retain all their separations
because the reduced grid is squarefree and avoids the
two endpoints. The leading coefficient of \(C^\sharp\)
is a unit at this place by the complete geometric test.
A true \(\xi\) is algebraic by \(C^\sharp(\xi)=0\)
and must be integral, since otherwise its square term
strictly dominates. Hence both of the polynomial
conditions would survive on reduction, contradicting
the unit gcd. This transfer does not assume reduction
of the original tableau, or integrality of an unknown
fit vector.

Grid convention: [exact fixed-grid proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
Run with Python/python-flint:

    python3 replay.py
