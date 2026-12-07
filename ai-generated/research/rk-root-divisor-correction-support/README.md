# Sharp output support for independent nonlinear tree corrections

Status: exact algebraic theorem and replay, independently peer audited. This is about changing **output weights** while retaining all lower elementary weights and the entire scalar stability function, not minimum ordinary-order stage counts. In the adaptive statements the added stage matrix may depend on the desired correction; inactive predecessor stages do not count toward output support.

## 1. The exact fixed-library answer

Fix a grade \(n\ge3\) and a nonempty family \(T\) of **nonchain** rooted trees of order \(n\). Write \(\tau_j\) for the chain with \(j\) vertices. For a stage matrix \(A\), let a correction row \(w^\top\) have prescribed raw elementary weights
\[
 w^\top\Phi_v(A)=
 \begin{cases}e_v&v\in T,\\0&|v|\le n,\ v\notin T,\end{cases}
 \qquad w^\top\Phi_{\tau_j}(A)=0\quad(j\ge1).
\tag{1}
\]
Adding this row to existing output weights changes precisely the selected grade-\(n\) entries through that grade, and fixes every coefficient of the scalar stability series. The latter is equivalent to fixing the scalar stability function, not just its first \(n\) coefficients. Raw, conventional, and relative normalizations differ by invertible coordinate scales over the respective paid rings; the choice in (1) is raw.

A **root divisor** of a rooted tree \(t\) is obtained by retaining any submultiset of the child subtrees at its root, with each retained child subtree left intact. The empty submultiset gives the one-vertex tree. Let
\[
 {\cal D}(T)\coloneqq
 \{v:\ v\text{ is a root divisor of some }t\in T\}.
\tag{2}
\]
Equivalently, if \(U\) is the set of distinct child types occurring in \(T\) and \(m_u(t)\) is their root multiplicity, the root divisors are indexed by the finite downward-closed set
\[
 \Lambda_T=\bigcup_{t\in T}\prod_{u\in U}\{0,\ldots,m_u(t)\}.
\]
Do not confuse these root divisors with arbitrary rooted prunings or with edge contractions.

**Theorem 1.** If one fixed stage matrix and one fixed set \(J\) of modifiable output entries solve (1) for every target row \((e_t)_{t\in T}\), then
\[
                         |J|\ge |{\cal D}(T)|.
\tag{3}
\]
This holds over any nonzero commutative ring. If \((n-1)!\) is a unit, the bound is attained by a fixed explicit stage matrix, and also by a fixed lower triangular matrix with any prescribed common diagonal. Additional stages with zero correction weight may be used. Over an infinite field, with any fixed stage matrix, a generic target cannot be corrected with fewer than (3) nonzero entries even if the modifiable entries are selected after seeing the target. For \(T=\{t\}\) and a nonzero target over a field, the bound holds even if the entire stage matrix is chosen adaptively.

### Lower bound by root-sum stumps

We will show that all the vectors \(\Phi_v(A)|_J\) for \(v\in{\cal D}(T)\) must be linearly independent over a field. Suppose there is a nonzero relation among them. Choose a term \(v\) of maximal order with nonzero coefficient, and choose a target \(t\in T\) of which \(v\) is a root divisor. Let \(u\) consist of the complementary root branches, so \(v\#u=t\) under rooted sum. Multiply the relation coordinatewise by \(\Phi_u(A)|_J\). The identity
\[
                      \Phi_{a\#u}=\Phi_a\odot\Phi_u
\tag{4}
\]
is the elementary-weight recursion. Every resulting term has order at most \(n\), and the terms of order exactly \(n\) are distinct: adding a fixed multiset to child multisets is injective. Only the chosen term yields \(t\). Apply a correction row supported on \(J\) that realizes \(e_t=1\) and all other targets zero. Conditions (1) annihilate every other summand and force the nonzero coefficient of \(v\) to vanish, a contradiction.

This proves (3). Over a nonzero commutative ring, reduce modulo any maximal ideal; the assumed ability to solve (1) for all targets supplies the required target rows after reduction. For a singleton \(T=\{t\}\) over a field, only its one nonzero correction is needed in the relation argument; its value can be divided out. In particular the bound is independent of the chosen stage matrix. The same singleton conclusion holds over rings when the nonzero target is a unit.

For the generic assertion, fix \(A\) over an infinite field. For each support set \(J\) with fewer than \(|{\cal D}(T)|\) indices, the rows supported there satisfying all the zero conditions in (1) form a linear subspace. Its image in the target coordinates is a **proper** linear subspace by (3). There are finitely many such \(J\). Thus the targets achievable with too few entries lie in a finite union of proper linear subspaces. Here generic means outside that union; it is not a claim about a specific target or about varying \(A\).

### Attainment by a shared predecessor library and a root grid

Reuse the integer profile library: its stage types are rooted trees, and the row of type \(a\) has \(A_{a,v}\) equal to the multiplicity of child type \(v\) of \(a\). A stage family closed under child subtrees suffices for evaluating these profiles. Its row at \(a\) counts root-preserving homomorphisms into \(a\).

A useful simplification of the earlier edge inclusion-exclusion is
\[
 D_{u,v}=\sum_{S\subseteq L(u)}(-1)^{|S|}H_{u-S,v},
\tag{5}
\]
where \(L(u)\) consists of the original **nonroot** leaves, distinguished by occurrence, and \(u-S\) deletes those leaves only. Here \(H_{a,v}\) is the profile at stage \(a\). Indeed the image of a root-preserving homomorphism is root-connected, so it hits every edge if and only if it hits every original nonroot leaf. Inclusion-exclusion over those leaves gives the same edge-surjective count \(D_{u,v}\) as the previous formula over all edges. For the one-vertex target the sum has a single term. In particular \(D_{u,v}=0\) for \(|v|<|u|\), equals \(\sigma(u)\delta_{uv}\) on \(|v|=|u|\), and vanishes on **every chain** \(v\) when \(u\) is nonchain. A root-preserving chain image cannot cover a branching target.

For every \(u\in U\), use the stages \(u-S\) in (5) and their child-subtree closure as one common predecessor family \({\cal P}\). It includes the origin stage and has no type of order above \(n-1\). Define a row on those stages by
\[
                  \ell_u^\top\coloneqq
       \frac1{\sigma(u)}\sum_{S\subseteq L(u)}(-1)^{|S|}
                              \mathbf e_{u-S}^\top .
\tag{6}
\]
It has weight zero on every tree of order less than \(|u|\), and value \(\delta_{uv}\) for \(|v|=|u|\). No assertion about larger orders is needed. All required divisions are by factors of \((n-1)!\).

Append an output stage for each nonzero grid vector \(k\in\Lambda_T\) with row
\[
                       a_{k,:}=\sum_{u\in U}k_u\ell_u^\top
\tag{7}
\]
on the common predecessors. Let \(k=0\) use the already present origin stage. This is a fixed explicit matrix; the appended stages have no connections to each other. Only these \(|\Lambda_T|\) grid stages need modifiable output entries, so inactive predecessor stages are counted separately.

For each target \(t\), form the normalized tensor forward difference on its box:
\[
 \omega_{t,k}=
 \begin{cases}
 \displaystyle\prod_{u\in U}
 \frac{(-1)^{m_u(t)-k_u}\binom{m_u(t)}{k_u}}{m_u(t)!},
                    &k_u\le m_u(t)\text{ for all }u,\\
 0,&\text{otherwise}.
 \end{cases}
\tag{8}
\]
The sum against a monomial \(k^\alpha\) is zero if any \(\alpha_u<m_u(t)\), and is one if \(\alpha=m(t)\). This is the ordinary finite-difference identity for a univariate polynomial (each difference reduces the degree, and the difference of order \(m\) of \(X^m\) is \(m!\)), applied separately to each variable. It is an exact integer identity before normalization.

For an input tree \(v\), its stage profile on the grid is the polynomial
\[
 \Phi_v(A)_k=\prod_{z\text{ a root child occurrence of }v}
                  \left(\sum_{u\in U}k_u\ell_u^\top\Phi_z\right).
\tag{9}
\]
The \(\Phi_z\) on the right are the predecessor profiles. For \(k=0\), (9) is the pure origin profile as well. A nonzero term in the expansion can assign child \(z\) only to a variable \(u\) with \(|z|\ge |u|\), by (6). If its exponent vector is \(\alpha\), then \(\sum_u|u|\alpha_u\le |v|-1\). To survive (8) it must have \(\alpha\ge m(t)\), hence
\[
            n-1=\sum_u|u|m_u(t)
               \le\sum_u|u|\alpha_u\le |v|-1 .
\]
For \(|v|\le n\), equality is compulsory. Every assigned child then has the same order as its variable type; (6) forces it to be that very type, with coefficient one. Thus \(v=t\), and the unique surviving assignment gives one. This proves
\[
                         \omega_t^\top\Phi_v=\delta_{tv}
                               \quad(|v|\le n).
\tag{10}
\]
This checks repeated children by their occurrences, with no missing symmetry multiplier.

For a chain input of any order, (9) is constant (the leaf) or linear in \(k\). If \(t\) has at least two root children, (8) annihilates all such polynomials. If \(t\) has just one root child \(u\), then \(u\) is nonchain since \(t\in T\). Formula (5) makes its factor in (9) vanish on every nonleaf chain input, and its one difference also kills the leaf. Consequently \(\omega_t^\top\Phi_{\tau_j}=0\) for every \(j\), including beyond the paid grade.

The correction is \(w=\sum_{t\in T}e_t\omega_t\). Every grid index occurs in at least one box, and its coefficient there in (8) is a unit under the stated factorial guard. Thus over an infinite field the generic combination actually uses all \(|\Lambda_T|\) entries. This proves attainment in (3).

To prescribe a common diagonal \(\gamma\), use \(A+\gamma I\): the contraction identity of the integer library expresses each shifted \(\Phi_v\) as \(\Phi_v(A)\) plus smaller contracted-tree terms with powers of \(\gamma\). For \(|v|\le n\), every additional term is annihilated by (10); for a chain all contractions are chains and hence still annihilated. A unit strict-entry scaling \(\rho A\) is also allowed, by dividing each correction weight by \(\rho^{n-1}\). The theorem does not require \(\gamma\) to be a unit or positive. If a preexisting lower triangular tableau is to be kept, take \(\gamma\) equal to its first diagonal and reuse that pure-diagonal stage for the library origin. No old row needs a connection to a new stage. For strict SDIRK, take the old common nonzero diagonal. This fixes the old elementary weights through \(n-1\) and its full stability function precisely, whatever those old weights are.

## 2. Some sharp consequences and accounting for stages

Let \(N_n\) be the number of all rooted trees through grade \(n\), and \(\mathcal B_n\) the nonchains of grade \(n\).

* For \(T=\{t\}\), the exact minimum number of nonzero correction weights, even with adaptive choice of \(A\), is
  \[
                     \prod_{u}(m_u(t)+1).
  \tag{11}
  \]
  A bush with \(n-1\) leaves needs \(n\) entries. A nonchain tree whose root has just one child needs only two entries, regardless of the depth of its internal branching. These do not assert that two stages suffice for the latter tree: the predecessor work can be substantial.
* For \(T=\mathcal B_n\), every tree of order below \(n\) is a root divisor: add enough root leaves to make order \(n\); since \(n\ge3\), the result is nonchain. The only grade-\(n\) root divisors are the targets. Thus the exact fixed-library support is \(N_n-1\), not just the number of independent top nonlinear coordinates. It is also \(N_{n-1}+|T|\) for any \(T\supseteq\{\text{order-}n\text{ trees with a root leaf}\}\). The first values for the full nonlinear target set at \(n=3,4,5,6,7,8\) are \(3,7,16,36,84,199\).
* In the full nonlinear case the support bound is attainable with exactly that many **total** stages. Use the smaller direct tree library \(\mathcal T_{\le n}\setminus\{\tau_n\}\), closed under children; each normalized row (5) for \(t\in\mathcal B_n\) has the desired correction on all inputs through \(n\) and kills all chains. More generally the direct library needs only the leaf-prunings of the selected targets and their child closure. It could use more modifiable entries than (3), so for selected sparse sets its total-stage and support costs should be kept separate. In the full case every lower tree is an actual leaf-pruning of a target, by the same root-leaf addition. The direct library attains both lower bounds (and no extra inactive stages). Appending it to an existing method needs only \(N_n-2\) new stages, since its first stage is shared; at most \(N_n-1\) output entries are changed. No claim of minimal added stages is made when other original output entries or new stage coefficients can also be changed.
* In general (7) uses \(|{\cal P}|+|\Lambda_T|-1\) total stages (one shared origin). This construction is exact with signed output weights; it guarantees neither bounded coefficients nor nonnegative correction weights. A nontrivial correction already has zero total output weight by (1), so nonnegative correction weights alone could not suffice over the reals.

The lower bound is a stump-pairing rank statement on the **modifiable output coordinates**, not a dimension estimate based on all tableau parameters. It is not an upper/lower theorem for ordinary order-\(n\) existence, nor a claim that every order-\((n-1)\) method requires this many stages.

## 3. If stage coefficients are allowed to depend on the target

There is an exact reduction to a finite weighted moment problem. For every child type \(u\) with \(|u|\le n-1\), introduce a scalar variable \(X_u\) of weighted degree \(|u|\). The tree \(v\) corresponds to the monomial \(X^{m(v)}\), of weighted degree \(|v|-1\). At each stage put \(X_u=(A\Phi_u)_i\). Then an arbitrary correction with \(k\) active output entries realizes a signed atomic functional
\[
        L(P)=\sum_{i=1}^{k}w_iP(x_i),\qquad
        L(X^{m(v)})=\begin{cases}e_v&v\in T,\\0&|v|\le n,\ v\notin T.\end{cases}
\tag{12}
\]
Conversely every such atomic functional can be realized on an explicit matrix with exactly those active outputs, using inactive predecessors. Use the full integer profile library through \(n-1\), whose invertible profile matrix allows one row \(a_i^\top\) to prescribe arbitrarily the values \(a_i^\top\Phi_u=x_{i,u}\) for all the child types. Append that row for each atom with output \(w_i\). The predecessor chains of order greater than \(n-1\) are zero by strict support (their longest root-to-leaf chain has at most \(n-1\) vertices); hence the total correction kills all chains beyond \(n\), as well as the paid chains by (12). This converse assumes the same factorial-unit guard, sufficient for the predecessor inverse, and the correction extends to a prescribed common diagonal as before. Thus adaptive minimum **output support** is exactly the least number of atoms in (12), with extra inactive stages permitted.

There is a useful intrinsic lower bound on that number. For a field and for each integer \(d\) from zero to \(n-1\), define \(C_d(e)\) with rows indexed by monomials of weighted degree \(d\), and columns by those of weighted degree \(n-1-d\). Its entries are the prescribed moments of their products, zero for unselected trees. Then
\[
            k\ \ge\ \sum_{d=0}^{n-1}\operatorname{rank} C_d(e).
\tag{13}
\]
To prove this, choose a nonsingular minor of size \(\operatorname{rank}C_d\) for each \(d\). Use their rows and columns together and order the blocks by \(d\). Every entry above the block diagonal is a moment of weighted degree less than \(n-1\) and is zero, while the diagonal blocks are the chosen invertible minors. The entries below these blocks, unconstrained higher moments, exist in any atomic representation. The resulting matrix is invertible and factors through the \(k\) active atoms via their row and column monomial values and diagonal weights. This proves (13). In the singleton case its diagonal ranks sum precisely to (11), because each root divisor has its unique complementary monomial.

For the full nonchain target set and an infinite field, each intermediate block \(1\le d<n-1\) generically has full possible rank, the smaller of the numbers of row and column monomials. To see this, take \(j\) equal to that smaller number of monomials. There exist \(j\) points at which both monomial evaluation matrices have full column rank: the distinct monomials in either family are independent polynomials, so nonvanishing evaluation minors exist and their product remains a nonzero polynomial in the point coordinates. Prescribe the top moments as sums of evaluations at these points. Every entry of the intermediate block is a product of two positive-degree monomials, never a single chain variable, so setting the forbidden chain moment to zero does not change this block. Its factorization by the two full-column-rank evaluation matrices has rank \(j\). This demonstrates a nonzero minor polynomial in the free target values. Each block can choose its own witness; their nonzero minor polynomials have nonzero product, which establishes the simultaneous generic claim. For \(d=0,n-1\) the rank is one for a nonzero target. Writing \(a_j\) for the number of rooted trees of order \(j\), the generic adaptive lower bound therefore becomes
\[
                    \sum_{d=0}^{n-1}\min(a_{d+1},a_{n-d}).
\tag{14}
\]
Here generic means outside a proper algebraic subset. The values for \(n=3,\ldots,10\) are \(3,4,6,8,12,16,25,34\). This is an output-weight rank bound, not full-stage Hankel realization. It is generally much smaller than the fixed universal (3); we do not claim sharpness of (14) in all grades.

## 4. Sharp small-grade adaptive examples

For \(n=3\) the only target nonchain is the bush, and (11) gives three active weights.

At \(n=4\), use variables \(x=X_{\bullet}\), \(y=X_{[\bullet]}\), and the two child variables of weighted degree three (chain and bush). The free nonlinear moments of weighted degree three are
\[
                    L(x^3)=a,\quad L(xy)=b,\quad
                    L(X_{[\bullet,\bullet]})=c .
\]
All smaller moments and the degree-three chain variable moment are zero. If \(a\ne0\), four atoms suffice: take \(x_i=i\) for \(i=0,1,2,3\), weights \(a(-1)^{3-i}\binom3i/6\), \(y_i=(b/a)x_i^2\), bush child variable \((c/a)x_i^3\), and chain child variable zero. Ordinary third differences verify every moment, and (13) forces four. Thus the generic adaptive answer is **four**, versus **seven** for a fixed universal matrix.

At \(n=5\), the free moments involving only the child variables \(x,y\) of weights one and two are
\[
 L(x^4)=a,\qquad L(x^2y)=b,\qquad L(y^2)=c .
\]
The other free moments are \(L(xX_u)\) for the two types \(u\) of order three, and \(L(X_u)\) for the nonchain types \(u\) of order four. The order-four chain child variable has target zero. Assume \(a\ne0\) and \(ac-b^2\ne0\), a generic condition.

Over a real closed field, six atoms attain (13). The following construction avoids solving a nonlinear moment system. Set \(x_i=i\) for \(0\le i\le5\), \(P(X)=\prod_{i=0}^5(X-x_i)\), and
\[
                         w_i=\frac{a x_i+\beta}{P'(x_i)} .
\tag{15}
\]
The Lagrange leading-coefficient identity \(\sum_i x_i^j/P'(x_i)=0\) for \(j<5\), and one for \(j=5\), shows that the moments of powers \(0,1,2,3\) vanish and the fourth is \(a\). If the symmetric target matrix \(\begin{pmatrix}a&b\\b&c\end{pmatrix}\) is indefinite, choose \(\beta=a\); (15) then has three positive and three negative entries. For a definite target choose \(\beta=-a/2\); the signs then give four positive and two negative entries if \(a>0\), and the reverse if \(a<0\). None of the weights is zero.

Use the nondegenerate symmetric form \(\langle v,z\rangle=\sum_iw_iv_iz_i\) on the six atom coordinates. The independent vectors \(\mathbf1,\mathbf x\) span a totally isotropic plane \(V\). Its orthogonal quotient \(V^\perp/V\) is two-dimensional, with inertia equal to the inertia of the form minus \((2,2)\): splitting off each isotropic vector with a dual isotropic partner removes a hyperbolic plane. By the weight signs, the quotient inertia is exactly the target matrix's. The class of \(\mathbf x^{\odot2}\) has norm \(a\ne0\). Its one-dimensional orthogonal complement in that quotient has the sign of \(c-b^2/a\).

For an explicit representative in this complement, take \(v_i=\mu_i/w_i\) for \(\mu=(-1,3,-3,1,0,0)\). Third differences make \(\mathbf v\) orthogonal to \(\mathbf1,\mathbf x,\mathbf x^{\odot2}\); it is not in \(V\), since its last two coordinates vanish and it is nonzero. Its norm \(q=\langle v,v\rangle\) has the required nonzero sign. Therefore
\[
 \mathbf y=\frac ba\mathbf x^{\odot2}
          +\sqrt{\frac{c-b^2/a}{q}}\ \mathbf v
\tag{16}
\]
is defined over the real closed field. It is orthogonal to \(\mathbf1,\mathbf x\), has pairing \(b\) with \(\mathbf x^{\odot2}\), and squared norm \(c\). These are exactly the remaining lower constraints and top moments involving \(y\).

For a child type \(u\) of order three, set its atom coordinate to \((L(xX_u)/a)x_i^3\). For one of order four set it to \((L(X_u)/a)x_i^4\), including zero for the chain child type. Equation (15) verifies all their lower and top moments. This proves realization of an arbitrary generic degree-four weighted target by six atoms. The block ranks in (13) are \(1,1,2,1,1\); hence **six** is sharp over a real closed field, versus **sixteen** for a fixed universal matrix. Neither construction needs a new ODE model, or implies that its total stage count is practical.

## 5. Exact replay

Run `node verify.js`; the expected exact JSON receipt is included. Leaf-only inclusion-exclusion was independently compared with full occurrence-edge inclusion-exclusion for all 200 target types through grade eight (18,619 edge masks, 1,515 nonzero collected terms). The tensor-grid construction was checked for 218 complete, selected and singleton target families, including every nonchain singleton through grade eight. All 111,613 raw correction coordinates and longer-chain checks passed, along with 83,189 graded triangular entries certifying independence of the divisor profiles. The exact checks also cover 5,806 scaled common-diagonal-shift coordinates, 28,430 composite-ring coordinates and 28,430 direct full-library coordinates.

The adaptive grade-four construction passed 60 raw coordinate checks on five rational target vectors. The grade-five construction passed 126 checks on six rational target lists using exact arithmetic in the quadratic algebra of (16), covering both definite signs and indefinite targets. All generic catalecticant rank witnesses through grade ten achieve (14), independently checked modulo the prime 65,537 (hence their integer minors are nonzero). The receipt specifies each deterministic witness seed and each block rank. These are mathematical identities and exact arithmetic checks, not empirical accuracy rankings or Lean-native results.
