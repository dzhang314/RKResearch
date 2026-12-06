# Sharp nonnegative-coefficient ERK order ceilings for five, six and seven predecessors

Status: independently peer-audited mathematical proof and exact rational replay; not a Lean formalization. The peer reviewed §§1–5 and independently replayed all three certificates.

**Theorem.** Let \(k\in\{5,6,7\}\). Over every ordered field, an ERK tableau with \(A,\mathbf b\ge0\) and at most \(k\) nonzero entries in each row has order at most \(4k-3\). This bound is attained over every real closed field. In particular the real ceilings are
\[
\begin{array}{c|ccc}
 k&5&6&7\\ \hline
 \text{maximum order}&17&21&25 .
\end{array}
\tag{1}
\]
The same attaining orders are feasible for varying-diagonal DIRK and strict SDIRK with at most \(k\) strict predecessors and all physical coefficients nonnegative; we do not assert matching implicit upper bounds. The construction uses real algebraic coefficients, not necessarily rational ones. Rational quadrature obstructions separately restrict the rational coefficient domain.

This proof extends the four-predecessor norm obstruction by one recurrence used for all three values of \(k\). Both upper and lower certificates use exact rational arithmetic, without bounded-abscissa assumptions or numerical optimization in the proof.

## 1. Reduction to positive moment mixtures

Suppose an ERK tableau as in the theorem satisfies the order-\(p_0\) conditions, where \(p_0=4k-2\). Set \(\mathbf c=A\mathbf 1\) and \(C=\operatorname{diag}(\mathbf c)\); vector powers are entrywise. For \(0\le j\le 2k-3\),
\[
 \mathbf b^\top\left(A\mathbf c^j-\frac{\mathbf c^{j+1}}{j+1}\right)^{\odot2}=0,
\tag{2}
\]
by expanding the three order-\((2j+3)\) elementary weights. Nonnegative \(\mathbf b\) implies vanishing of each squared stage defect wherever \(b_i>0\). Nonnegative \(A\) ensures \(c_i\ge0\), and a zero-clock row is zero.

For each \(i\) with \(b_i,c_i>0\), the local quadrature
\[
 Q_i(f)\coloneqq\sum_{\ell<i}\frac{a_{i\ell}}{c_i}f(c_\ell/c_i)
\tag{3}
\]
is positive, has at most \(k\) distinct nodes and, by (2), is uniform-exact through degree \(2k-3\). The uniform polynomial integral is denoted by \(I\). The mixture weights \(p_0 b_i c_i^{p_0-1}\) are nonnegative and sum to one. They make the average of the \(Q_i\) exactly uniform through degree \(4k-4\), since
\[
 \sum_{i:\ b_i,c_i>0}p_0 b_i c_i^{p_0-1}Q_i(X^j)
    =p_0\mathbf b^\top\! C^{p_0-2-j}A\mathbf c^j
    =\frac1{j+1}\quad(0\le j\le p_0-2).
\tag{4}
\]
These are order-\(p_0\) elementary weights; zero-clock rows cause no exception. We will show that no such positive mixture exists.

## 2. Local orthogonal-polynomial recurrence

Put \(Y=X-1/2\), and let \(G_j(Y)\) be the monic centered Legendre polynomials with uniform squared norms \(h_j\). Their rational recurrence is
\[
 G_0=1,\quad G_1=Y,\quad G_{j+1}=YG_j-\beta_jG_{j-1},
 \qquad h_0=1,\quad \beta_j=h_j/h_{j-1}
                      =\frac{j^2}{4(4j^2-1)} .
\tag{5}
\]
These identities are valid for coefficientwise polynomial integration over any ordered field.

Consider any positive quadrature \(Q\) with at most \(k\) nodes, uniform-exact through degree \(2k-3\). The functions \(G_0,\ldots,G_{k-1}\) on its distinct-node support are pairwise \(Q\)-orthogonal, and the first \(k-1\) have their uniform norms. Define
\[
                      z\coloneqq Q(G_{k-1}^2)/h_{k-2}\ge0.
\tag{6}
\]
If \(z>0\), the \(k\) orthogonal functions are independent, and thus form a basis of the space of functions on that support. Self-adjointness of multiplication by \(Y\) and (5) show that \(YG_{k-1}\) has zero coefficients in \(G_j\) for \(j<k-2\) and coefficient \(z\) in \(G_{k-2}\). Consequently for some scalar \(s\)
\[
                       YG_{k-1}=sG_{k-1}+zG_{k-2}
\tag{7}
\]
on the support. If \(z=0\), the last function vanishes on the support by positivity, so the same identity holds with \(s=0\). This includes all cases of fewer or repeated nodes.

Here is a short exact recurrence for all the higher squared norms. On the formal \(k\)-dimensional coordinate space with basis \(\mathbf e_0,\ldots,\mathbf e_{k-1}\), define \(T\) by
\[
 \begin{aligned}
 T\mathbf e_j&=\mathbf e_{j+1}+\beta_j\mathbf e_{j-1}
                      &&(0\le j<k-1),\\
 T\mathbf e_{k-1}&=s\mathbf e_{k-1}+z\mathbf e_{k-2},
 \end{aligned}
\tag{8}
\]
omitting the second term for \(j=0\). Define the coefficient vectors
\[
 \mathbf v_j\coloneqq\mathbf e_j\ (0\le j<k),\qquad
 \mathbf v_{j+1}\coloneqq T\mathbf v_j-\beta_j\mathbf v_{j-1}
                     \ (j\ge k-1).
\tag{9}
\]
By (5) and (7), \(G_j=\sum_i v_{j,i}G_i\) on the support, even in the degenerate \(z=0\) case. Hence
\[
 r_j\coloneqq\frac{Q(G_j^2)}{h_j}
       =\frac{\sum_{i=0}^{k-2}h_i v_{j,i}^2
                     +z h_{k-2}v_{j,k-1}^2}{h_j}.
\tag{10}
\]
For mixed products \(Q(G_jG_\ell)\), replace the squares in the numerator by the corresponding products and omit the division by \(h_j\). This gives every required moment coordinate as a rational polynomial in \(z,s\). The squared norms are even in \(s\), by reflecting \(Y\) and using the parity of the \(G_j\). We therefore write them as polynomials in \(z,t\), where \(t\coloneqq s^2\ge0\).

## 3. Strict positive inequalities give the upper bounds

For \(k=5,6,7\), the recurrence (8)–(10) gives the following pointwise strict inequality for every \(z,t\ge0\):
\[
                     r_{2k-2}>\frac{r_{k-1}+r_k+3r_{k+1}}5 .
\tag{11}
\]
Here are compact finite exact certificates. Let \(P\) denote the left side minus the right side; it has bidegree \((k,k-1)\) in \(z,t\). Calculate its rational power coefficients from (8)–(10). In all three cases, the coefficients of \(P(z+1/8,t)\) and \(P(z,t+1/2)\) are nonnegative and their constant terms strictly positive. This proves strict positivity in both unbounded strips.

On \(0\le z\le1/8,\ 0\le t\le1/2\), its tensor Bernstein coefficients of bidegree \((m,n)=(k,k-1)\), after setting \(x=8z,\ v=2t\), are
\[
 B_{ij}=\sum_{a=0}^{i}\sum_{b=0}^{j}
        [z^at^b]P\,8^{-a}2^{-b}
        \frac{\binom ia\binom jb}{\binom ma\binom nb}.
\tag{12}
\]
Bisect any cell whose coefficients are not all positive, alternately in the two directions starting with \(x\). Midpoint subdivision uses repeated exact averages of adjacent Bernstein coefficients. The companion verifier checks both shifted polynomials and obtains:
\[
\begin{array}{c|r|r|l}
 k&\text{final cells}&\text{maximum depth}&\text{smallest final coefficient}\\\hline
5&45&8&205768802657592743/10105972148142080000\\
6&46&8&23903520722740074347/733973388900433920000\\
7&46&8&24828868542785521811867989/745878349409065886841569280
\end{array}
\tag{13}
\]
Every listed coefficient is strictly positive. The Bernstein basis is nonnegative and sums to one on each cell, so this is a strict polynomial inequality over any ordered field, not merely a comparison of real samples.

Finally, (4) forces the average of every \(r_j\), for \(k-1\le j\le2k-2\), to be one, since \(G_j^2\) has degree at most \(4k-4\). Averaging (11) gives \(1>(1+1+3)/5=1\), a contradiction. This proves the three upper bounds.

## 4. Matching positive quadrature mixtures

For the lower bounds we construct positive mixtures of \(k\)-node rules, each uniform-exact through degree \(2k-3\), whose averages are exact through degree \(4k-5\). This is enough to attain order \(p=4k-3\), as explained in the next section.

Use the \((k-1)\)-by-\((k-1)\) uniform symmetric Jacobi block with zero diagonal and adjacent entries \(\sqrt{\beta_1},\ldots,\sqrt{\beta_{k-2}}\). Append the final adjacent entry \(\sqrt z\) and final diagonal \(s\). Its spectral measure at the first coordinate is a probability quadrature \(Q_{z,s}\), with simple nodes and positive weights: the irreducible tridiagonal eigenvector recurrence determines all coordinates from a nonzero first coordinate. Its normalized moment of degree \(j\) is the first diagonal entry of the \(j\)-th matrix power. Any return path from the first coordinate that uses the final free edge has length at least \(2k-2\), so all lower moments are exactly uniform.

All nodes lie strictly in the centered interval \((-1/2,1/2)\) provided
\[
 z>0,\qquad |s|+a_k z<\frac12,\qquad
 a_k=\frac{2(2k-3)}{k-1}.
\tag{14}
\]
Indeed, the leading block has the simple interior zeros of \(G_{k-1}\) as eigenvalues. The Schur complements of \(I/2\pm J\) give (14) because the bottom inverse diagonal entry of the corresponding leading block is \(G_{k-2}(1/2)/G_{k-1}(1/2)=a_k\). The latter endpoint ratio follows from \(G_j(1/2)=1/\binom{2j}{j}\).

For each of the following rows, use the indicated \(k\) pairs of integer parameters \((i,j)\). For a given pair define
\[
              z\coloneqq \frac{i}{2N a_k},\qquad
              s\coloneqq\frac{(N-i)j}{2N^2}.
\tag{15}
\]
Use both signs of \(s\), each with half the corresponding pair's probability.
\[
\begin{array}{c|r|l}
 k&N&\text{integer pairs }(i,j)\\\hline
5&40&(11,33),(9,37),(38,33),(6,6),(35,4)\\
6&40&(7,11),(4,16),(1,16),(32,5),(7,38),(36,21)\\
7&80&(14,77),(11,43),(74,1),(8,1),(71,1),(9,78),(8,51)
\end{array}
\tag{16}
\]
Every pair satisfies (14), since \(0<i,j<N\). Thus the rules have strictly positive weights and distinct interior nodes. Their moments are algebraic; in fact their moments themselves are rational because the monic multiplication recurrence (8) gives them without square roots.

To obtain the pair probabilities, solve the square linear system whose columns consist of
\[
                         (1,r_{k-1},r_k,\ldots,r_{2k-3})^\top,
\tag{17}
\]
evaluated on each of the \(k\) pairs, with all-one right side. This is a rational linear system. The exact replay verifies that its determinant is nonzero and every Cramer probability exceeds \(1/100\). All the odd moments of the sign-symmetric mixture vanish. The even relative squared norms in (17) give a triangular basis for the high even moments, since \(G_j^2\) is monic of degree \(2j\). Thus the mixture is exactly uniform through degree \(4k-5\). The verifier also checks all these moments directly by computing \(T^j\mathbf e_0\) from (8) and extracting the first component.

We need slightly more for the common positive diagonal: the target should lie in the full interior of the convex hull of these high moment coordinates. The even affine rank is \(k-1\), by the determinant in (17). The odd differences from the first \(k-1\) signed pairs have rank \(k-1\): the verifier forms the matrix of the odd coordinates \(Q(G_\ell G_{\ell+1})\), \(\ell=k-1,\ldots,2k-3\), by the mixed version of (10) and checks a nonzero determinant. These coordinates also form a triangular basis for the corresponding odd moments. Hence all signed rules together have full affine rank \(2k-2\) in grades \(2k-2,\ldots,4k-5\). The target is a strictly positive convex combination of a full affine spanning set and is consequently in the interior.

## 5. From local mixtures to actual tableaux

For completeness, the positive local-mixture induction used here requires the following at grade budget \(g=p-1\): each rule must have the uniform moments through degree \(m-1\), \(m=\max(1,\lfloor g/2\rfloor)\), and the average must have all moments through degree \(g-1\). At \(p=4k-3\), these are precisely \(m-1=2k-3\) and \(g-1=4k-5\), the requirements just proved.

A local moment of index \(j\) represents integration of a stage-profile monomial of degree \(j\), hence has grade \(j+1\). A product with total grade at most \(g\) contains at most one factor of index \(j\ge m\). Consequently averaging over the local rules preserves all such products: the low factors have fixed exact values and the one possible high factor is exact in average. At each prescribed positive clock \(x\), scale the normalized rule's nodes by \(x\) and weights by \(x\). Replace each predecessor slot independently by a finite mixture of earlier stages with the corresponding clock and one lower grade budget. In a product of weight-vector entries that uses the same predecessor slot more than once, combine its trees by rooted sum before applying the inductive exactness. This gives the exact expected stage weight vector profile for every tree of the required grade. At grade zero, a stage with prescribed clock \(x>0\) needs only one earlier origin stage, with coefficient \(x\) in the explicit case (or \(x-\gamma\) and diagonal \(\gamma\) in the common-diagonal case, using an initial stage of clock \(\gamma\)). Concatenate these finite constructions and choose positive output quadrature weights exact through degree \(p-1\) but not degree \(p\). Such a rational quadrature exists: start from the positive interior \(p\)-node Gaussian rule and solve degrees zero through \(p-1\) for the weights as the nodes vary. The solution varies continuously. Varying one node changes the integral of the monic node polynomial with nonzero derivative, since the product of the other \(p-1\) node factors integrates to the nonzero Gaussian weight times its value at the omitted node. Thus arbitrarily nearby rational nodes and the uniquely determined rational positive weights can be chosen for which that integral is nonzero. The next bush elementary weight then fails and the tableau has exactly order \(p\).

For a common positive diagonal \(\gamma\), the strict part of a row at clock \(x\) instead uses the moment functional
\[
                   I_\lambda(f)\coloneqq I(f)-\lambda f(1),
                       \qquad\lambda=\gamma/x.
\tag{18}
\]
For sufficiently small \(\lambda\ge0\), take the leading Jacobi block of the normalized positive-moment functional \(I_\lambda/(1-\lambda)\), and append the same \(z,\pm s\). The finite Gram matrices defining its first recurrence coefficients remain positive definite by continuity. Return paths still fix all moments through degree \(2k-3\), now of the perturbed functional. Nodes and strict weights remain positive and uniformly away from the interval endpoints by (14) at zero and continuity; multiply the normalized weights by \(1-\lambda\). The full interior result in §4 implies that the perturbed target through degree \(4k-5\) remains in the convex hull of the perturbed finite rules for all sufficiently small \(\lambda\). Thus the local mixtures exist uniformly on a neighborhood of zero. A single sufficiently small positive \(\gamma\) works throughout the finite recursive construction, because all predecessor ratios in these mixtures are bounded below by a fixed positive number. The common diagonal self-stage contribution is recursively expanded in tree order, with each occurrence of the fixed \(\gamma\) having grade one; the same local-product argument applies to the remaining strict moments. This is the positive local-mixture construction, not a replacement of nonlinear expressions by functions of their means.

All choices can be made over the real algebraic numbers: the Jacobi coefficients use algebraic arithmetic, the eigenvalues are algebraic, and a convex combination of algebraic coordinates containing an algebraic target can be chosen algebraic by removing affine dependencies and solving the resulting square linear system. Choose a sufficiently small rational \(\gamma\) and rational output nodes and weights. The resulting finite tableaux transfer to every real closed field. The proof does not claim a uniform bound on number of stages or a rational attainment at these orders.

## Exact replay

Run `node verify.js` under an ordinary JavaScript runtime supporting BigInt (for example, Node.js). It verifies the rational polynomial positivity certificates, all convex-mixture determinants, the exact probability bounds, the interior-node guards, and the direct moments independently of the relative-norm coordinates. No numerical eigensolver, arbitrary-precision floating-point library, or Lean compiler is needed.
