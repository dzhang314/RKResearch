# Sharp order ceiling for bounded-row-sparsity explicit Runge–Kutta methods

Status: general mathematical proof, independently audited §§1–5, exact standalone replays passed. No Lean compilation. The cases of one and two earlier nonzeros per row were already studied in the project; this proves the exact all-sparsities envelope, with a universal paid-ring construction rather than only rational existence. No claim that the resulting stage counts are minimal or that the theorem is new in the literature.

**Theorem.** Let \(k\ge0\), \(p\ge1\), and let \(R\) be a nonzero commutative unital ring. There exists an explicit Runge–Kutta tableau of **exact ordinary order \(p\)** over \(R\), with at most \(k\) nonzero entries in each row of \(A\), if and only if
\[
                        p\le(k+1)^2,\qquad p!\in R^\times.
\tag{1}
\]
There is a universal such tableau with coefficients in \(\mathbb Z[1/p!]\), whose specialization gives the result over every paid ring. In particular the sharp unrestricted-stage ceiling over characteristic-zero fields, and over rings in which the ceiling factorial is a unit, is \((k+1)^2\). Over a field of positive characteristic \(\ell\) it is \(\min((k+1)^2,\ell-1)\). Equivalently, with the factorial condition paid, the least allowable maximum row support for order \(p\) (with arbitrarily many stages) is \(\lceil\sqrt p\rceil-1\).

The necessity follows from a single determinant. The sufficiency requires showing that no lower-degree identity of the sparse stage profiles obstructs the exact-flow profile; the key is a finite interpolation lemma for polynomials with coefficients in an arbitrary module. This is why the construction works even over rings with zero divisors.

## 1. Upper ceiling and a density consequence

Write \(\mathbf c=A\mathbf1\) and use tree grade \(|t|-1\). Set \(D=(k+1)^2\). At a fixed stage \(i\), the matrix
\[
 H_i\coloneqq\bigl((A\mathbf c^{\odot(r+s)})_i\bigr)_{0\le r,s\le k}
\tag{2}
\]
is a sum of at most \(k\) rank-one matrices
\(a_{ij}(1,c_j,\ldots,c_j^k)^T(1,c_j,\ldots,c_j^k)\).
It thus factors through \(R^k\), and its determinant is zero over any commutative ring: pad the two rectangular factors to square matrices of size \(k+1\), inserting a zero column and zero row, and apply determinant multiplicativity. This does not use field rank. It in fact suffices that the row uses at most \(k\) distinct predecessor clocks after grouping their coefficients, irrespective of the number of physical entries. Define the determinant column \(\mathbf d\) by \(d_i=\det H_i\).

Each entry of (2) is the Butcher weight of the extension of the bush with \(r+s\) leaves. A determinant term is their rooted sum over \(r=0,\ldots,k\). Its grade is
\[
 \sum_{r=0}^k(r+\pi(r)+1)=D
\]
for every permutation \(\pi\), and its forest factorial is \(\prod_r(r+\pi(r)+1)\). Thus if the tableau had order at least \(D+1\), the denominator-cleared order conditions, with their forced unit factorials, would give
\[
 \mathbf b^T\mathbf d=\frac1{D+1}
           \det\left(\frac1{r+s+1}\right)_{0\le r,s\le k}.
\tag{3}
\]
The right side is a unit by the Cauchy determinant formula: all numerator index differences and all denominators are paid integers. The left side is zero, a contradiction in a nonzero ring. Also every order-\(p\) tableau forces \(p!\) to be a unit by its chain condition. The argument covers \(k=0\), where \(\mathbf d=\mathbf c\) and the ceiling is one, and does not otherwise use explicitness (the lower construction does).

More generally, for any tableau of order \(p>D\), the vector \(\mathbf d\) is supported only at stages with at least \(k+1\) distinct predecessor clocks carrying nonzero row coefficients, and the same rooted sums with additional leaf children give
\[
 \mathbf b^T C^j\mathbf d
   =\frac{\det((r+s+1)^{-1})_{0\le r,s\le k}}{D+j+1},
                  \qquad 0\le j<p-D.
\tag{4}
\]
The shifted Hilbert moment matrix of size \(\lceil(p-D)/2\rceil\) from these moments is invertible (all factors paid). Factoring through the distinct clocks on the support of \(b_i d_i\) shows there must be at least \(\lceil(p-D)/2\rceil\) such clocks, hence at least that many output-supported rows with at least \(k+1\) distinct predecessor clocks. With a zero clock removed by one additional factor \(C\), the analogous lower bound on the number of nonzero such clocks is \(\lfloor(p-D)/2\rfloor\). This conclusion holds without a field assumption, by the same square-padding determinant argument. For explicit tableaux these predecessor clocks are necessarily earlier stages. No assertion about minimum total stage count follows just from this local count.

## 2. A weighted moment lemma valid with module coefficients

Fix a commutative ring \(S\), an \(S\)-module \(M\), and an integer \(g\ge0\) such that \(g!\) is a unit in \(S\). Polynomials with coefficients in \(M\) mean finite sums of monomials with coefficients in \(M\); substitution by scalar polynomials, formal differentiation, and multiplication by scalar polynomials are defined coefficientwise. There is no multiplication of two module coefficients.

We use two elementary facts repeatedly.

First, a polynomial of degree at most \(g\) in each variable with coefficients in \(M\) is zero if all its evaluations on the integer grid \(\{0,\ldots,g\}^N\) are zero. In one variable this is the invertible Vandermonde matrix with integer differences of size at most \(g\); apply this one variable at a time. This works for arbitrary \(M\), including torsion modules.

Second, multiplication by a scalar polynomial monic in some variable is injective on module polynomials, even if \(M\) has torsion, by comparing the highest coefficient in that variable. In particular each nonzero difference of two distinct variables acts injectively. Division by such a monic linear factor has remainder obtained by identifying those variables, exactly as for scalar polynomials.

### 2.1. The diagonal arrangement of symmetric polynomials

Let \(f(Y_1,\ldots,Y_r)\) be a symmetric polynomial with coefficients in \(M\), \(1\le r\le g\). Suppose its restriction is the zero polynomial whenever the \(r\) variables are grouped into at most \(k\) distinct argument variables, and \(k<r\). If \(f\ne0\), then
\[
                             \deg f\ge k(k+1).
\tag{5}
\]
Here the grouping premise refers to polynomial identities under substitutions \(Y_i=Z_{\alpha(i)}\), not merely equality at numerical sample points.

To prove (5), observe the additional consequence of the vanishing on any such grouping: **every first partial derivative of \(f\) also vanishes on that grouping.** Formal differentiation of the zero restricted polynomial with respect to one group variable gives the sum of \(\partial_i f\) over that group. By symmetry these partials restrict to the same polynomial (differentiate the identity under exchanging the two original indices). The group size is a unit since it is at most \(r\le g\), so each partial is zero.

Now take any grouping into \(k+1\) nonempty groups, obtaining the polynomial \(h(Z_1,\ldots,Z_{k+1})\). On each hyperplane \(Z_i=Z_j\), it and all its first partials vanish, by the preceding observation on the merged grouping and the formal chain rule. Thus \(h\) is divisible by each \((Z_i-Z_j)^2\). The simultaneous divisibility is valid for module coefficients, not a hidden appeal to unique factorization: suppose \(h=P u\), where \(P\) is the product of the already processed pair differences squared. On the next hyperplane \(L=Z_i-Z_j=0\), \(P\) specializes to a product of nonzero differences of the remaining variables, each monic up to sign in one of them. (Only the very same unordered pair could specialize identically to zero, and it has not yet been processed.) Multiplication by this specialized product is injective. The zero value of \(h\) forces \(u|_{L=0}=0\), so \(u=L u_1\). The zero partial derivative \(\partial_i h\) on that hyperplane then forces \(u_1|_{L=0}=0\), because \(\partial_i L=1\). Thus \(u_1=L u_2\) and we may include \(L^2\) in \(P\). Repeating proves
\[
                       h=\left(\prod_{i<j}(Z_i-Z_j)^2\right)u .
\tag{6}
\]
The scalar product is homogeneous of degree \(k(k+1)\), so (6) has no terms below that degree. If \(\deg f<k(k+1)\), then \(\deg h\le\deg f\) forces \(h=0\).

The same argument can now be applied to groupings into \(k+2\) variables, since all groupings into at most \(k+1\) vanish and the next degree threshold is larger. Continue until \(r\) singleton groups. It follows that the original \(f=0\), proving (5). If \(r\le k\), the premise already includes the singleton grouping, so \(f=0\) immediately.

### 2.2. No low-weight identity for \(k\)-atomic moments

Let the independent formal indeterminates \(U_j\), \(j\ge0\), have weight \(j+1\). Consider substitution by the moment polynomials of \(k\) atoms:
\[
                     U_j\longmapsto
          \sum_{\alpha=1}^k a_\alpha x_\alpha^j .
\tag{7}
\]
On polynomials in the \(U_j\) with coefficients in \(M\) of weight at most \(g<D=(k+1)^2\), this substitution is injective in the sense that a zero resulting polynomial implies a zero original polynomial.

Separate an identity by ordinary degree \(r\), the number of moment factors, since the substitution (7) is homogeneous of that degree in the \(a\) variables. The constant case is immediate. For a homogeneous part \(G_r\) with \(r\ge1\), temporarily substitute **\(r\)** atoms and take the coefficient
\[
 f(Y_1,\ldots,Y_r)\coloneqq
 [a_1a_2\cdots a_r]\,G_r\left(U_j=\sum_{i=1}^r a_iY_i^j\right).
\tag{8}
\]
This is symmetric in the \(Y_i\), since permuting the atom pairs leaves the expression invariant. The map to (8) is injective on homogeneous moment polynomials of degree \(r\): a monomial \(\prod_j U_j^{e_j}\), \(\sum_j e_j=r\), gives all orderings of its multiset of exponents on the \(Y_i\), each with coefficient \(\prod_j e_j!\), a unit. Different moment monomials have disjoint exponent multisets. The total degree of \(f\) is at most \(g-r\).

Suppose the substitution with \(k\) atoms is zero. For any grouping map \(\alpha:\{1,\ldots,r\}\to\{1,\ldots,k\}\), replace its atom amplitudes by the sums \(\sum_{i:\alpha(i)=j} a_i\) and its nodes by \(X_j\). The resulting zero polynomial is exactly the \(r\)-atom substitution with \(Y_i=X_{\alpha(i)}\). Taking the coefficient in (8) gives the identity
\[
                           f(X_{\alpha(1)},\ldots,X_{\alpha(r)})=0 .
\tag{9}
\]
Thus \(f\) vanishes on every grouping into at most \(k\) variables. For \(r\le k\) it is already zero on the singleton grouping. Otherwise \(r\ge k+1\), and \(g<(k+1)^2\) implies \(\deg f\le g-r<k(k+1)\). By (5) it is zero as well. The injectivity of coefficient extraction (8) now forces \(G_r=0\). This proves the assertion for each ordinary homogeneous degree, and therefore the whole polynomial. For \(k=0\) the only permitted weight is zero, which is trivial.

This is a weighted injectivity statement only below \(D\). At \(D\) the determinant \(\det(U_{r+s})_{0\le r,s\le k}\) is a polynomial identity under (7), nonzero over every nonzero scalar ring: the anti-diagonal monomial \(U_k^{k+1}\) occurs only from the reverse permutation, with coefficient \(+1\) or \(-1\). The proof requires units through the weight budget, not arbitrary rational coefficients or a field's fraction arithmetic.

## 3. Sparse stage identities cannot obstruct the exact-flow curve below grade \(D\)

Assume \(k\ge1\). A feasible stage profile through grade \(g\) consists of the values \(\Phi_t(A)_i\) for all rooted trees \(|t|-1\le g\), at some stage of some finite explicit tableau over \(S\) with at most \(k\) nonzero entries per row. Output weights are irrelevant here. A collection of \(k\) feasible stage profiles can be used as the predecessors of a new stage: take disjoint copies of their tableaux in chronological order, append the new row with any prescribed coefficients \(a_\alpha\) on their chosen stages, and put zero elsewhere. This remains sparse and explicit. The profiles may be repeated by using separate copies; zero row coefficients simply do not consume support.

For a tree \(t\) of grade \(h\), let \(F_t=t!/|t|\) be its forest factorial, an integer divisor of \(h!\). Define its exact polynomial stage profile
\[
                             \phi_t(x)\coloneqq x^h/F_t .
\tag{10}
\]
This is well-defined for \(h\le g\) by the unit hypothesis. It respects rooted sum by multiplication and extension by formal integration from zero.

**Identity lemma.** For \(g<D\) and \(g!\) a unit, let \(\sum_t v_t\Phi_t\), \(v_t\in M\), be a linear combination of trees of grades at most \(g\). If it vanishes at every feasible stage profile, then \(\sum_t v_t\phi_t(x)=0\) as a polynomial in \(x\) with coefficients in \(M\). Equivalently, any such identity valid on every sparse stage also holds on the entire exact-flow curve. Products of tree values are included, because rooted sum replaces their products by one tree with the sum of the grades.

**Proof by induction on \(g\).** At grade zero the only weight is the constant leaf one, and the conclusion follows by evaluating at the origin stage.

For a positive grade budget introduce the appended stage with \(k\) predecessor profiles \(w^{(\alpha)}\) and coefficients \(a_\alpha\) described above. At its root, the factor contributed by a child tree \(u\) is
\[
                    \sum_{\alpha=1}^k a_\alpha w_u^{(\alpha)}.
\tag{11}
\]
Substitute the product of these factors for each tree at the new stage in the assumed identity. The result is zero for all choices of the \(a_\alpha\) and the predecessor profiles. Expand the products. In each slot separately, the resulting expression is a linear combination of rooted sums of predecessor trees, of total grade at most \(g-1\): the sum of their grades is at most the grade of the original tree minus its positive number of root children. The leaf term is constant. This remains true with the other slots and the coefficients \(a_\alpha\) fixed as scalar values in \(S\); the resulting coefficients belong to \(M\). The induction hypothesis therefore allows us to replace that arbitrary feasible predecessor profile by the curve \(\phi(x_\alpha)\) for any \(x_\alpha\in S\), preserving the identity. Do so one slot at a time, keeping the other still-unreplaced slots arbitrary. The identity now holds for every choice of \(a_\alpha,x_\alpha\in S\), with each root factor (11) equal to
\[
                    F_u^{-1}\sum_\alpha a_\alpha x_\alpha^{|u|-1}.
\tag{12}
\]
Equivalently, it is a weighted polynomial \(G(U_0,\ldots,U_{g-1})\) with coefficients in \(M\) and weight at most \(g\), evaluated by the moment substitution (7). (Each root child contributes weight \(|u|\), so the weighted budget is exactly the original tree grade.) The resulting polynomial has degree at most \(g\) in each scalar variable \(a_\alpha,x_\alpha\). Since it vanishes at all their values, the integer-grid Vandermonde fact in §2 makes it the zero polynomial. By the weighted moment lemma, \(G\) itself is zero. Finally substitute the independent values
\[
                                U_j=x^{j+1}/(j+1)
\]
into each term of \(G\). This is a legal substitution using integers only through \(g\). A child factor (12) becomes \(x^{|u|}/u!\), so the product over the root children is precisely (10). We obtain the desired zero polynomial with coefficients in \(M\), completing the induction. \(\square\)

Note that the conclusion does not claim that there are no sparse identities at all below \(D\). It claims that any such identities also vanish on the exact-flow curve, which is exactly what is needed for existence of order conditions.

## 4. Universal paid-ring attainment and exact order

The passage from identities to actual tableaux must not use a field-only duality argument. Fix \(p\le D\) and work in the universal scalar ring \(S=\mathbb Z[1/p!]\). Choose a grade budget \(g<D\) with \(g\le p\) as specified below. Let \(\mathcal T_g\) be the finite set of rooted trees through grade \(g\). In the free finite module \(S^{\mathcal T_g}\), let \(V\) be the span of all feasible sparse stage profile columns. Put
\[
                       M\coloneqq S^{\mathcal T_g}/V .
\tag{13}
\]
Write \(\bar e_t\) for the image of its standard coordinate vector. By definition the \(M\)-valued tree expression \(\sum_t\bar e_t\Phi_t\) vanishes on every feasible profile. The identity lemma proves the polynomial identity
\[
                  \sum_{t\in\mathcal T_g}\bar e_t
                      \frac{x^{|t|-1}}{F_t}=0 .
\tag{14}
\]
Consequently for **any** scalar moment list \(v_0,\ldots,v_g\in S\), replacing each monomial \(x^j\) coefficientwise by its scalar \(v_j\) in (14) proves
\[
                  (v_{|t|-1}/F_t)_{t\in\mathcal T_g}\in V .
\tag{15}
\]
This proves genuine module membership, not merely membership after tensoring with a field or reduction modulo prime ideals.

By the definition of span, (15) is a finite \(S\)-linear combination of feasible stage profiles. Take disjoint copies of the finite sparse explicit tableaux giving those chosen profiles, and use the combination coefficients as output weights on their designated stages (zero elsewhere). The block-disjoint explicit tableau remains row-sparse and its elementary weights through grade \(g\) are exactly (15). All entries lie in \(\mathbb Z[1/p!]\).

If \(p=D\), take \(g=p-1\) and \(v_j=1/(j+1)\). Each elementary weight through order \(p\) is then \(1/((|t|)F_t)=1/t!\). The upper ceiling in §1 forbids higher order. If \(p<D\), take the larger budget \(g=p\), set
\[
                  v_j=\frac1{j+1}\ (0\le j<p),\qquad v_p=0 .
\tag{16}
\]
This gives all the same exact order-\(p\) conditions, and the order-\((p+1)\) bush has elementary weight \(\mathbf b^T\mathbf c^{\odot p}=0\), so its denominator-cleared residual is \(-1\). This fails over every nonzero ring, whether or not \((p+1)!\) is a unit. The higher budget uses only **forest** factorials of grade at most \(p\), and the moment \(v_p=0\), never the inverse of \(p+1\). This is the exact-order, rather than just order-at-least-\(p\), guard.

For \(k=0\), \(D=1\) and the one-stage origin with weight one suffices. Specialize the universal tableau constructed above along the canonical homomorphism \(S\to R\) whenever \(p!\) is a unit. The sparsity can only decrease, the paid order conditions remain true, and the failure at the next order remains true (by the upper ceiling or by the explicit residual \(-1\)). This proves (1).

## 5. Finite construction algorithm and scope of the stage bound

The preceding existence proof can be made a finite exact search, without relying on unbounded stage enumeration. For a fixed grade budget \(g\), use the complete \(k\)-ary dependency tree of depth \(g\) as one universal sparse explicit block: leaves are origin rows, each internal node has \(k\) distinct earlier predecessor rows, and its \(k\) edge coefficients are independent scalar indeterminates. There are
\[
         s_g=\sum_{j=0}^{g}k^j \text{ stages},\qquad e_g=s_g-1
                        \text{ independent edges}
\]
for \(k\ge1\). The root profile through grade \(g\) of any feasible sparse stage can be reproduced by assigning edge values in this block: unfold its ancestry, copying repeated predecessors and padding missing ones by zero coefficients; the depth-\(g\) cutoff is exact because passing through an extension reduces the child grade. This is an induction on the remaining grade, not an approximation of a differential equation.

Each root-profile coordinate of grade \(j\) is a polynomial homogeneous of total degree \(j\) in the edge coefficients (one coefficient factor per tree edge). Consequently its degree in each variable is at most \(g\). Interpolation on the finite integer grid \(\{0,\ldots,g\}^{e_g}\) expresses its value at any \(S\)-assignment as the same scalar combination of its grid values, simultaneously in all profile coordinates. All interpolation denominators are differences of size at most \(g\), hence units in \(S\). Thus \(V\) is spanned by a finite list of integer tableaux of this one fixed block size.

Form the integer matrix whose columns are those root profiles, and solve for the target (15) over the localization \(S\), for example by integer Smith normal form and the permitted factorial denominators. A solution is guaranteed by §4. At most all grid blocks, \(s_g(g+1)^{e_g}\) total stages, suffice; unused columns can be omitted. Over a field one may select a basis of at most \(|\mathcal T_g|\) actual profile columns, giving the simpler bound \(s_g|\mathcal T_g|\). No such basis-selection claim over a general ring is made. These are extremely loose construction bounds, not competitive stage counts at small \(k\).

The determinant obstruction uses rows with few distinct earlier clocks, so it remains valid for stronger patterns such as a bound on distinct clock classes used by each row. The attaining construction has the stated physical row sparsity; it does not assert that other patterns (bandwidth, named low-storage forms, or stability constraints) have the same ceiling. The result concerns ordinary rooted-tree order and says nothing by itself about numerical quality.
