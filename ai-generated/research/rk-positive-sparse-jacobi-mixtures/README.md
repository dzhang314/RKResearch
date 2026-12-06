# Two-free-parameter Jacobi mixtures for positive sparse RK

Status: independently audited mathematical proof and exact determinant/moment checks passed. No Lean compilation. This supplements the [positive local-mixture construction](../rk-positive-sparse-mixtures) and [quasi-Gaussian sparse lower bounds](../rk-positive-sparse-quasi-gauss). It improves existence with all physical coefficients \(a_{ij},b_i\ge0\), not unrestricted minimum-stage counts.

**Theorem.** For every integer \(k\ge3\), there are ERK, varying-diagonal DIRK and strict SDIRK tableaux with at most \(k\) strict predecessors per row, all coefficients nonnegative, of every exact order
\[
                           1\le p\le 2k+4
\tag{1}
\]
over every ordered field. The coefficients can be chosen rational. For \(k\ge4\), every exact order
\[
                           1\le p\le 2k+5
\tag{2}
\]
is attainable with nonnegative real algebraic coefficients, hence over every real closed field.

In particular the positive-coefficient ERK order ceiling for \(k=3\) is exactly ten, over every ordered field: the upper bound \(4k-2\) from the orthogonal-norm argument agrees with (1). No sharp upper claim is made here for DIRK or strict SDIRK, or for larger \(k\).

## 1. Which local mixtures suffice

Recall the positive predecessor-mixture construction. At tree-grade budget \(g=p-1\), it suffices to have a finite positive mixture of local quadratures, each using at most \(k\) interior nodes, such that every rule is exact for the uniform moments through degree \(m-1\), where
\[
                    m=\max(1,\lfloor g/2\rfloor),
\]
and their average is exact through degree \(g-1\). Indeed, a product of local moments \(U_j\) of weights \(j+1\), total weighted degree at most \(g\), has at most one factor of index \(j\ge m\). The mixture therefore preserves all such products, not only the first moments. The independent predecessor mixture and rooted-sum induction then gives the exact-flow stage profile in average. With the common positive diagonal \(\gamma\), the same construction instead uses the strict-part moment functional
\[
           I_\lambda(f)=I(f)-\lambda f(1),\qquad
           I(f)=\int_0^1 f(X)\,dX,\qquad \lambda=\gamma/x
\tag{3}
\]
at target clock \(x\). It suffices that such local strict mixtures exist uniformly for all sufficiently small positive \(\lambda\), on positive nodes bounded away from zero. A single sufficiently small \(\gamma>0\) works through the finite recursion. The self-stage extension is recursively expanded before averaging, as in the prior proof; no nonlinear function of a mean substitutes for the actual mixture.

For exact ordinary order \(p\), choose the positive rational output quadrature exact through degree \(p-1\) but not \(p\) from that proof. Concatenate the recursively constructed stage-profile components with their product output weights. The output root clocks are exactly its prescribed nodes, so the next bush condition fails. This works for every smaller budget as well, and the one-stage case covers order one.

We will construct two moment mixtures:
- for (1), each rule exact through degree \(k\), average through \(2k+2\), rationally;
- for (2), each rule exact through degree \(2k-3\), average through \(2k+3\), algebraically.

The first suffices for \(g=2k+3\), since \(m=k+1\). The second suffices for \(g=2k+4\) when \(k\ge4\), since two factors of index at least \(2k-2\) would have weight \(4k-2>2k+4\). The same weighted check works for all smaller budgets.

## 2. A density and interior lemma for rational local rules

The following elementary rationalization principle is useful repeatedly. Work first over the reals. Suppose a positive quadrature on \(k\) distinct nodes strictly in \((0,1)\) is exact for \(I\) through degree \(k\). Such rules with rational nodes and rational weights are dense among these rules.

To prove this, fix the first \(k-1\) nodes and write \(P(X)\) for their monic node polynomial. For exactness of the full node polynomial the last node must satisfy
\[
                        x_k=\frac{I(XP)}{I(P)}.
\tag{4}
\]
The denominator is nonzero: on the original rule, whose exactness includes degree \(k-1\), \(I(P)=w_kP(x_k)\ne0\). Approximate the first \(k-1\) nodes by distinct nearby rationals and choose the last by (4), then solve the first \(k\) moment equations for the weights (degrees zero through \(k-1\)). This is square Vandermonde interpolation. All numbers are rational. The nodes and weights remain distinct, interior and positive by continuity. The last moment is exact because the full monic node polynomial has integral zero and vanishes at every node. This proves the density.

Suppose we already have a finite set of positive \(k\)-node real rules, each exact through degree \(d\ge k\), whose high moment vectors from degree \(d+1\) through some degree \(L\) have the uniform target in the interior of their convex hull in the full space of those high coordinates. Then there is a finite set of positive rational \(k\)-node rules, exact through degree \(k\), whose high moment vectors through degree \(L\) have the corresponding uniform target in their full-dimensional convex interior, provided \(d\le 2k-1\).

Here is why enlarging the varying coordinates to include degrees \(k+1,\ldots,d\) preserves interior. Consider the real set of all distinct, positive, interior \(k\)-node rules exact through degree \(k\). Its convex hull of the high vectors contains the target by the assumed mixture. If the target were not interior, a nonzero supporting linear functional would exist in this finite-dimensional space. The original convex interior in the high coordinates forces that functional to vanish on degrees \(d+1,\ldots,L\). The remaining coordinates of degrees \(k+1,\ldots,d\) can be varied freely in a neighborhood of any original rule while keeping degrees zero through \(k\) fixed. Indeed the map from the \(k\) nodes and \(k\) weights to the first \(2k\) moments (degrees zero through \(2k-1\)) has invertible derivative. A vector annihilating its derivative would give a polynomial of degree at most \(2k-1\) with both value and derivative zero at all \(k\) distinct nodes, since every weight is positive; this polynomial must be zero. The inverse function theorem applies on the open set of distinct interior nodes and positive weights. The remaining supporting functional is therefore zero too, a contradiction. This proves full-dimensional interior.

By the definition of convex hull, an interior target is already interior to the hull of some finite set of rules: choose a small hypercube around it within the hull and represent its finitely many vertices by finite convex combinations. Approximate the resulting finitely many rules rationally using (4). The interior containment persists under sufficiently small perturbations, because an inscribed ball gives a strictly positive uniform margin in each unit supporting direction. The target and new high vectors are rational, so their finite convex representation can be chosen rational. For example, remove affine dependencies from any positive representation until the used vectors are affinely independent, then solve the rational linear system uniquely. This gives a rational positive mixture.

The finite rational set is also valid under a sufficiently small perturbation (3). For each rule keep its first \(k-1\) nodes fixed, use \(I_\lambda\) in (4), and solve the Vandermonde weight equations with the perturbed moments. The rule remains exact through degree \(k\), positive and interior. The finitely many high vectors and target moments change continuously; convex interior persists for \(0\le\lambda\le\lambda_0\) for some \(\lambda_0>0\). All nodes are uniformly away from zero and one on this interval. For rational \(\lambda\), the nodes, weights and a chosen convex mixture are rational. This establishes the rationalizing principle for both the explicit and common-positive-diagonal constructions.

## 3. Positive Jacobi rules with two free parameters

Use the centered variable \(Y=X-1/2\). The monic orthogonal polynomials of the uniform functional have zero middle recurrence coefficients, positive offdiagonal norm ratios
\[
                 \beta_j=\frac{j^2}{4(4j^2-1)}
\tag{5}
\]
and endpoint values \(G_j(1/2)=\binom{2j}{j}^{-1}\). These follow directly from the shifted Rodrigues formula, as in the quasi-Gaussian proof. The symmetric Jacobi matrix of size \(k-1\) has zero diagonal and consecutive offdiagonals \(\sqrt{\beta_1},\ldots,\sqrt{\beta_{k-2}}\). Its eigenvalues are the simple interior zeros of \(G_{k-1}\).

Append one last row and column, with last offdiagonal \(\sqrt z>0\) and last diagonal \(s\). Denote the new size-\(k\) matrix by \(J_{z,s}\). Its normalized spectral measure at the first coordinate is a \(k\)-node quadrature \(Q_{z,s}\): its nodes are eigenvalues, and its weights are squared first coordinates of normalized eigenvectors. The eigenvalues are simple and all weights are strictly positive. Indeed the irreducible tridiagonal recurrence determines every coordinate of an eigenvector from its first, which cannot vanish. Symmetry then makes each eigenspace one-dimensional and gives positivity. Its moments are
\[
                           Q_{z,s}(Y^j)=(J_{z,s}^{\,j})_{11}.
\tag{6}
\]
An eigenvalue stays strictly in \((-1/2,1/2)\) if
\[
                 z>0,\qquad |s|+a_k z<\frac12,\qquad
                 a_k=\frac{2(2k-3)}{k-1}.
\tag{7}
\]
In fact the leading block of \(\tfrac12 I\pm J_{z,s}\) is positive definite, and its bottom inverse diagonal entry is the ratio
\(G_{k-2}(1/2)/G_{k-1}(1/2)=a_k\), by the cofactor formula and symmetry. The Schur complement condition is precisely (7). Thus (7) ensures all the required positivity and interior properties.

Every such rule is exactly uniform through degree \(2k-3\). Multiplication by \(Y\) in the orthonormal polynomial basis gives the same Jacobi recurrence on the leading entries. The return moment of degree \(j\) is a sum of paths of length \(j\) from the first coordinate back to the first; to use the last free edge and return needs at least \(2k-2\) steps. Therefore those lower moments cannot depend on the last edge or last diagonal and agree with the true moment functional. This uses only finitely many recurrence coefficients for any given moment. Replacing \(s\) by \(-s\) reflects the spectral quadrature about zero, because an alternating diagonal sign conjugates its matrix to \(-J_{z,s}\).

## 4. The moment equations for four symmetric pairs

Set
\[
        \rho=\beta_{k-2},\qquad B=\beta_{k-1},\qquad
        C=\beta_k,\qquad D=\beta_{k+1}.
\]
Consider the formal return-moment series in a variable \(h\). The tail starting just before the last free edge is
\[
 T_{z,s}=\frac1{1-zh^2/(1-sh)},\qquad
 T_*=\frac1{1-Bh^2/(1-Ch^2/(1-Dh^2/\cdots))}.
\tag{8}
\]
The second is the uniform Jacobi tail; the expression is only used through fixed finite degrees. These continued fractions follow by one Schur-complement elimination of \(I-hJ\) at a time, or by partitioning return paths at each first edge. If \(t_j\) are the coefficients of \(T_{z,s}\), then
\[
\begin{array}{lll}
 t_2=z,& t_3=zs,&t_4=z(z+s^2),\\
 t_5=zs(s^2+2z),&
 t_6=z(s^4+3zs^2+z^2),&
 t_7=zs(s^4+4zs^2+3z^2).
\end{array}
\tag{9}
\]
The true even coefficients at degrees two, four, six are respectively \(B\), \(B(B+C)\), and \(B(B^2+2BC+C^2+CD)\).

Prepend the one fixed adjoining edge of weight \(\rho\), so that
\[
                     F=(1-\rho h^2T)^{-1}.
\tag{10}
\]
Its even coefficients at degrees four, six and eight are, in order,
\[
\begin{split}
 &[h^4]F=\rho t_2+\rho^2,\\
 &[h^6]F=\rho t_4+2\rho^2t_2+\rho^3,\\
 &[h^8]F=\rho t_6+\rho^2(2t_4+t_2^2)+3\rho^3t_2+\rho^4 .
\end{split}
\tag{11}
\]
Its odd coefficients are \(\rho t_3\) at degree five, \(\rho t_5+2\rho^2t_3\) at seven, and \(\rho t_7+\rho^2(2t_5+2t_2t_3)+3\rho^3t_3\) at nine.

For a symmetric mixture of the signs of \(s\), the odd coefficients vanish. Consequently the even moment equations through degree eight for \(F\) are exactly
\[
\begin{split}
 \mathbb E z&=B,\\
 \mathbb E[z(z+s^2)]&=B(B+C),\\
 \mathbb E[z(s^4+3zs^2+z^2)+\rho z^2]
       &=B(B^2+2BC+C^2+CD)+\rho B^2.
\end{split}
\tag{12}
\]
Here the term \(\rho z^2\) accounts for the quadratic term in (11); omitting it would be incorrect.

There remain \(k-3\) fixed head edges to prepend to \(F\). The differences \(F-F_*\) start at degree four. A prepend with fixed edge weight \(\eta>0\) acts by \(L_\eta(U)=(1-\eta h^2U)^{-1}\). If the current differences start at degree \(d_0\), its deviation is
\[
 L_\eta(U)-L_\eta(U_*)=
 \frac{\eta h^2(U-U_*)}{(1-\eta h^2U_*)^2}
                  +O(h^{\,2d_0+4}),
\tag{13}
\]
by the finite formal geometric expansion. After \(j\) prepends the deviations start at degree \(4+2j\), and the next remainder starts at degree \(12+4j>11+2j\). Thus through degree \(9+2(j+1)\) there is only the fixed linear triangular transformation in (13). It shifts the leading degree up by two with a nonzero coefficient, so it is an invertible triangular transformation on the relevant deviation coordinates. Inductively (12) and sign symmetry give average uniform moments through degree \(9+2(k-3)=2k+3\) for the full \(k\)-node rules. Their high-coordinate affine ranks from degrees \(2k-2\) through \(2k+3\) are exactly the ranks of the six deviation coordinates of \(F\) from degrees four through nine.

The remaining odd rank test is simple. Apart from the nonzero factor \(zs\), the odd three-coordinate vector in (11) is an invertible triangular transform of
\[
                         (1,r,r^2-z^2+2\rho z),
                \qquad r=s^2+2z.
\tag{14}
\]
Indeed \(t_5/t_3=r\), and \((t_7+2\rho t_2t_3)/t_3=r^2-z^2+2\rho z\). This is the odd counterpart of the even moment transformation in (12).

## 5. A uniform exact certificate for all \(k\ge4\)

Write \(n=k-1\ge3\), so \(a_k=4-2/n\). Use the same four index pairs
\[
                  (i,j)=(3,5),(39,26),(13,30),(9,39)
\tag{15}
\]
at every \(n\), setting
\[
                   z=\frac{i}{80a_k},\qquad
                   s=\frac{(40-i)j}{3200}.
\tag{16}
\]
Use both signs of each \(s\). These satisfy (7), because \(a_k z=i/80\) and \(0<j<40\) imply \(s<(40-i)/80\). All parameters are rational.

The four columns consisting of mass one and the three left-side values in (12) form an invertible four-by-four matrix. Its Cramer numerators for the target consisting of mass one and the right sides in (12) all have the same positive sign as its determinant, for every integer \(n\ge3\). The companion exact integer polynomial certificate checks this without a floating-point interval. Set \(u=n-3\). Multiply each of the three moment rows (including its target entry) by common positive polynomial denominators. The resulting determinant and all four replacement-column determinants have degree 28 in \(u\), and all 29 integer coefficients of each are strictly positive. Thus all four barycentric probabilities are strictly positive even at the boundary \(u=0\). The program constructs the row polynomials from (5), (12), (15), (16), expands the determinants and tests their coefficient signs.

Similarly, the odd vectors (14) have rank three. After positive row-denominator clearing, the determinants of the four choices of triples are polynomial of degree five in \(u\), with all six coefficients of uniform nonzero sign (respectively positive, positive, negative, negative in order of omitted index). This is checked by the same independent exact arithmetic. All \(zs\) are nonzero.

The symmetric pair averages of the four rules have full even affine rank three by the Cramer determinant. Their signed differences have odd linear rank three by (14). The eight actual rules therefore have full affine dimension six in the high moment coordinates of degrees \(2k-2,\ldots,2k+3\). Give each of the two signs half its strictly positive solved probability. Their average is exactly the uniform target by (12) and (13), and the positive weights on a full affine spanning set put that target in the convex interior.

## 6. Three strict predecessors: a separate exact certificate

For \(k=3\) use \(v=\rho=\beta_1=1/12\), and put \(b=v+z\) for the following scalar moment formulas only. The three-by-three Jacobi node polynomial is \(Y^3-sY^2-bY+sv\). Thus \(m_0=1,m_1=0,m_2=v,m_3=0\), and
\[
\begin{split}
 m_4&=vb,&m_5&=vzs,\\
 m_6&=v(b^2+zs^2),&m_7&=vzs(2b+s^2),\\
 m_8&=v[b^3+zs^2(3b-v+s^2)].
\end{split}
\tag{17}
\]
Take the four pairs
\[
        (z,s)=(1/20,4/15),(3/40,1/5),(2/15,0),(1/30,23/60).
\tag{18}
\]
All satisfy \(z>0, |s|+3z<1/2\). Matching the average even moments through degree eight gives the following exact four positive probabilities, each split equally between the two signs:
\[
 \left(\frac{1768348}{4001715},
       \frac{1280768}{8238825},
       \frac{606649}{3112445},
       \frac{1385504}{6669525}\right).
\tag{19}
\]
The square linear system is invertible and the moment identities can be checked by the node recurrence (17), with exact uniform moments \(I(Y^{2j})=1/(2^{2j}(2j+1))\). The companion replay verifies positivity, all moments through eight, and the nonzero determinant by elimination. The odd differences at degrees five and seven have rank two: the ratios \(m_7/m_5\) for the first two pairs are respectively \(76/225\) and \(107/300\). Thus the seven distinct signed rules have full affine dimension five in the high coordinates of degrees four through eight, and the target is interior by (19). Each rule is exact through degree three. No ninth-grade local mixture with the higher fixed-moment degree is asserted here.

## 7. Completion, common diagonal, and coefficient domains

For \(k\ge4\), §5 gives a finite interior convex representation through degree \(2k+3\), with every component rule exact through \(2k-3\). The rationalizing principle of §2, with \(d=2k-3\) and \(L=2k+2\) (project the convex interior to those high coordinates), gives rational local rules exact through degree \(k\) and average through degree \(2k+2\), uniformly for the perturbed functional (3). For \(k=3\), §6 supplies full interior with \(d=k=3\), \(L=8=2k+2\), and the same rationalization. Section 1 therefore proves (1) and its rational ordered-field scope.

For the larger algebraic order (2) retain the full six-dimensional interior of §5. For small \(\lambda\ge0\), take the leading \((k-1)\)-by-\((k-1)\) Jacobi block from the centered moments of \(I_\lambda\), normalized to mass one. Its finite Gram matrices remain positive definite; recurrence coefficients are obtained by rational linear equations and norm ratios, and vary continuously. Append the same fixed last parameters \(z,\pm s\) in (16). Distinct interior eigenvalues and positive weights persist by (7) at zero and continuity; multiply the spectral weights by the total mass \(1-\lambda\). The return-path argument still fixes every moment through \(2k-3\) exactly to \(I_\lambda\), now with the possibly nonzero diagonal coefficients on the leading block. The finitely many high vectors and target change continuously, so their full convex interior containment persists for sufficiently small \(\lambda\). All nodes are then uniformly bounded away from zero. For rational or real algebraic \(\lambda\), the new Jacobi entries, eigenvalues, spectral weights and a chosen convex representation are real algebraic. The latter follows by selecting an affinely independent support and solving its algebraic linear system. Therefore §1 applies to a sufficiently small common rational \(\gamma>0\) through every finite recursive stage, with algebraic coefficients, and proves (2).

The rational output and local data obtained for (1) transfer to every ordered field. The algebraic data for (2) transfer to every real closed field. The argument is finite; it does not require that such a field be Archimedean. All coefficients and output weights are nonnegative. No stage-number efficiency or stability guarantee is claimed.

## 8. Exact replay and independent checks

Run `node verify.js` and compare its output with `EXPECTED.txt`. There are no external dependencies. The all-order certificate tests the integer coefficients of all five degree-28 even determinants (145 positive coefficients) and the four degree-five odd determinants. An independent rational tridiagonal multiplication, without the tail continued fractions, checks 476 exact moment identities across every (k=4,\ldots,20\), agrees with the even tail-system solution on all 17 cases, and checks their odd rank. The (k=3\) recurrence independently confirms (19).

The replay also constructs seven concrete rational three-node rules. For the four positive-sign parameters of (18), take the first two centered nodes as \((-1/3,14725/100000)\), \((-36288/100000,9901/100000)\), \((-46547/100000,0)\), and \((-31358/100000,20863/100000)\). The last node and weights are determined exactly by (4) and the lower moment equations; the other three rules use reflected first-two-node pairs. The program verifies strict interiority, positive weights, full high affine rank and all required moments through eight, both at \(\lambda=0\) and at \(\lambda=1/1000000\). For nonzero \(\lambda\), hold the first mixture probability fixed and solve the remaining six affine moment equations, verifying positivity of the solution. The continuity proof, not the single perturbation test, supplies the uniform small-diagonal guarantee.

Independent mathematical review covered the full proof. It also recomputed the determinant certificate with smaller common denominators, obtaining degree 17 polynomials with all 18 coefficients positive for each even determinant and degree four polynomials with uniform nonzero signs for the odd triples. The three-node exact barycentrics and odd rank were independently rechecked. This provides exact arithmetic and proof evidence, not native Lean verification.
