# A nonzero scale polynomial for every double-zero moment plane

**Theorem.** Let \(K\) be a field of characteristic zero, and choose any two-dimensional subspace \(V\) of the polynomials \(\operatorname{span}_K\{X^2,X^3,X^4,X^5,X^6\}\). There are at most eighteen nonzero scales \(t\) in the algebraic closure for which some nonzero \(p\in V\) has the four scaled moments of \(p(X/t)\) proportional to \((1,d,d^2,d^3)\) for some \(d\) with a nonzero proportionality constant. This is independent of the particular coefficients, and the proof also covers projection to a zero-dimensional projective image of the moment rows. It is an elementary statement about polynomial moments; it assumes no method or tableau.

Use the formal integral \(m_j(q)=\int_0^1(1-X)^j q(X)\,dX\), defined by \(m_j(X^i)=i!j!/(i+j+1)!\). The four entries indexed by \(0,1,2,3\) are \(m_2,m_3/3,m_4/8,m_5/20\). For the moment rows \(u(t),v(t)\) of a basis at scale \(t\), multiply both rows by \(t^6\) and denote their two-by-two minors by \(w_{ij}\). The [line/cubic determinant](../erk12-late-surplus-two-three-two-clock-pole-filter/README.md) is
\[
      \det\begin{pmatrix}
      w_{23}&-w_{13}&w_{12}\\
      -w_{13}&w_{12}+w_{03}&-w_{02}\\
      w_{12}&-w_{02}&w_{01}
      \end{pmatrix}.                                                   \tag{1}
\]
It necessarily vanishes if the projective line passes through the indicated point of the twisted cubic; if the two rows are dependent, every minor already vanishes.

Let \(b_i\in\mathbb Q^4\) be the scaled moments of \(X^i\). The contribution of degree \(i\) to either cleared row has the factor \(t^{6-i}b_i\). Every entry of their exterior product is divisible by \(t\) and has degree at most seven: products of the two degree-six terms and of the two degree-two terms wedge a vector with itself. Hence (1) is divisible by \(t^3\), with quotient of degree at most eighteen.

The quotient is **not identically zero**, for every \(V\), not just generically. Take a basis of the two polynomials in decreasing-degree echelon form: its distinct degrees are \(i>j\). The first nonzero term in their exterior product is at \(t^{12-i-j}\); only the two leading monomials can occur at that power. It is a nonzero scalar times \(b_i\wedge b_j\). Because (1) is homogeneous cubic in the wedge coordinates, the first possible coefficient of (1) is that scalar cubed times the monomial-pair determinant. Here are all ten exact values, oriented with the smaller degree first (reversing the pair just changes the sign):

| Degrees | Determinant |
|---|---:|
| 2, 3 | `-1/437070959015362560000` |
| 2, 4 | `-1/522645438873600000000` |
| 2, 5 | `-1/1049317183350374400000` |
| 2, 6 | `-73/170432064389486592000000` |
| 3, 4 | `-1/72845159835893760000000` |
| 3, 5 | `-1/63746018888535244800000` |
| 3, 6 | `-19/1939138154831491891200000` |
| 4, 5 | `-1/5463944476160163840000000` |
| 4, 6 | `-1/3787379208655257600000000` |
| 5, 6 | `-1/231398048565382938624000000` |

None vanishes in characteristic zero. All ten reductions are also nonzero in characteristic 1009. Thus the first possible coefficient does not cancel; ordinary univariate root counting finishes the proof. An increasing-degree echelon basis gives the analogous nonvanishing highest term at infinity. This is not a statement that there are eighteen actual scales, that every root realizes a cubic direction, or that all possible roots or poles can be tested by a single finite-field sample.

For the [aligned ERK12 two/three inlet](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md), two pertinent polynomials are \(J(P_*+5\tau B_r)\) and \(JE\). Their independence follows by differentiating and evaluating at 2: the first derivative is \(-4\tau/3\ne0\) there and the second is zero. Both vanish doubly at the origin. Whenever the tableau forces a nonzero member of this plane to realize the prefix Hermite direction, this lemma supplies a nontrivial eliminant in the physical scale, without an additional generic-leading-coefficient assumption. It does not alone exclude any stage count.

Replay: `python3 check.py`, Python standard library only. This is a written theorem and exact rational certificate, not a native Lean theorem.
