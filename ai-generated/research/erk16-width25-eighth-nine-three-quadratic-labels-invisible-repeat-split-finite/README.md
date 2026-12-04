# Three live sites in the split repeated-clock interval leave a finite clock set

Work in the genuinely nonuniform repeated \((m_G,n_G)=(10,9)\) case of the paired invisible fourth-grade ERK16 width-25 chart. The notation and assumptions are those of the [second-live extension](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-repeat-second-live/README.md): \(i<j\) are the two physical silent copies at the repeated numerical clock \(\eta\); \(R\) is the real degree-at-most-four model on the eight singleton silent sites; the proper live nonseed labels are the seven fixed interior Lobatto labels. Write \(a,b,c\) for the first, second and third proper live nonseed clocks in **physical** order, without assuming a numerical order. Assume the first two such sites lie strictly between \(i\) and \(j\).

**Theorem.** For fixed \(a,b,\eta\), the nonzero \(R\) is uniquely determined up to rescaling by four actual first/second proper moment constraints. If the third proper live site \(c\) also lies strictly between \(i,j\), the selected ordered triple \(a,b,c\) restricts \(\eta\) to at most two algebraic candidates: they are the roots of an explicit quadratic of nonzero leading coefficient. Hence this ordering has at most 420 clock candidates across its 210 ordered triples. These are candidates for a numerical clock, not tableaux or distinct real values. No closure or change to an unrestricted stage bound is claimed.

## 1. The first two physical rows determine the candidate polynomial

Let \(L_8\) be the shifted Legendre polynomial of degree eight. On polynomials \(R\) of degree at most four, use the linear functionals
\[
 \begin{aligned}
 A_m(R)&=\int_0^a X^mR(X)\,dX\quad(m=1,2,3),\\
 B_m(R)&=\int_0^b X^m(X-a)R(X)\,dX\quad(m=1,2),\\
 \rho_b&=bL_8(b)/(aL_8(a)).
 \end{aligned}
 \tag{1}
\]
Every denominator is nonzero; in particular \(a,b\) are proper fixed nodes, and the consecutive original \(L_8,L'_8\) have no common root.

By the actual split-tap result in the second-live proof, the first proper live receiver takes a nonzero coefficient from \(i\) and the original coefficient into any other live receiver between \(i,j\) is in the ratio \(uL_8(u)/(aL_8(a))\). Briefly, the weighted rows of the true advance of the repeat-supported pure column \(\mathbf z=\mathbf g^{\odot2}-R(C)\mathbf g\) have zero moments through degree six and cancel on the true seed pairs; zero at the literal origin, their nonzero values on the eight nonorigin live sites are the unique barycentric row. A zero first tap would then force the second tap zero and violate the five-moment determinant of the second-live theorem. This yields \(A_1(R)\ne0\) since the first row before the second silent copy has actual residual equal to \(\eta\,a_{a,i}(R(\eta)-g_i)\).

The actual scalar primitive with \(X^mR\), \(m=1,2,3\), after removing \(C^m\mathbf g\) and the three physical forward seed indicators, has error in \(F_8\), which vanishes on these live sites. Its only silent residual before \(j\) is at \(i\). At the first proper live site there are no proper live predecessors, and at the second the only such predecessor is \(a\). Eliminating that actual tap gives
\[
 \begin{split}
 A_2(R)&=\eta A_1(R),\qquad A_3(R)=\eta^2A_1(R),\\
 B_1(R)&=\rho_b(\eta-a)A_1(R),\qquad
 B_2(R)=\rho_b\eta(\eta-a)A_1(R).
 \end{split}
 \tag{2}
\]
The five forms in (1) are a basis of the dual five-dimensional polynomial space: this is exactly the already verified 42 ordered five-moment determinants from the second-live proof. Normalize \(A_1(R)=1\); then (2) fixes \(R\) and its five coefficients are polynomial functions of \(\eta\) of degree at most two. In particular the projective uniqueness holds for every real \(\eta\) within this split ordering, not only a generic clock value.

## 2. The third proper receiver contributes an actual quadratic equation

If \(c\) also precedes \(j\), use the same three actual scalar advances at the third proper receiver, this time with their linear combination corresponding to \(X(X-a)(X-b)R(X)\). It kills the previous proper live inputs at \(a,b\) and kills the origin. The physical \(Q\)-entries are cleared by their literal indicators, and the only silent difference before the second repeat is still \(i\). By the original tap ratio immediately from (1) with \(c\) in place of \(b\), this yields
\[
 \int_0^c X(X-a)(X-b)R(X)\,dX
           = \frac{cL_8(c)}{aL_8(a)}(\eta-a)(\eta-b)A_1(R).
 \tag{3}
\]
This uses the actual third physical receiver; no analogue is asserted for a proper live site beyond the second repeat.

After substituting \(R\) from (2), (3) is a quadratic polynomial condition on \(\eta\). To verify that its quadratic term is nonzero, one can avoid computing inverse matrices. Form the homogeneous matrix on \(1,X,\ldots,X^4\) of the four equations in (2) and the last equation in (3). Its determinant has degree at most two: after the displayed relations every row is a fixed form plus a degree-at-most-two multiple of the **same** form \(A_1\); terms containing two copies of \(A_1\) vanish. The independent exact replay verifies that this determinant has degree exactly two at all 210 ordered distinct proper triples, using the simple seven-root Lobatto reduction in the degree-four extension at prime 103. All denominators (primitive integer indices, the nonzero fixed \(a\), and \(L_8(a)\)) are explicitly nonzero on the reduction. The leading coefficient therefore remains nonzero in characteristic zero for the corresponding fixed triples. Consequently each ordered triple contributes at most two candidate clock values. The actual real requirement and timing conditions can discard candidates, but no candidate is asserted to yield a tableau.

The bound is a finite reduction only for a long split interval with three live proper receivers between the two repeated silent sites. It does not assert that such an interval is impossible.
