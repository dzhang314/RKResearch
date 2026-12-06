# Sharp order ceiling for DIRK with bounded strict-predecessor count

This extends the [sharp ERK](../erk-sparse-row-sharp-all-orders) and [common-diagonal](../sdirk-sparse-row-sharp-all-orders) sparsity results. Here the diagonal is allowed to vary from stage to stage and may be zero. The conclusion concerns ordinary rooted-tree order, with no stability, positivity, or minimum-stage assertion.

Let \(k\ge0\), \(p\ge1\), and let \(R\) be a nonzero commutative unital ring. A tableau is required to be lower triangular and to have at most \(k\) nonzero entries **strictly below the diagonal in each row**. Set
\[
 E\coloneqq(k+1)(k+2).
\tag{1}
\]

**Theorem.** Such a tableau of exact ordinary order \(p\) exists if and only if
\[
                          p\le E,\qquad p!\in R^\times .
\tag{2}
\]
There are universal witnessing tableaux over \(\mathbb Z[1/p!]\), whose specialization gives the result over every paid ring. In characteristic zero the sharp unrestricted-stage ceiling is \(E\); in characteristic \(\ell>0\) for a field, it is \(\min(E,\ell-1)\).

For comparison, with the same strict-predecessor bound \(k\), the explicit ceiling is \((k+1)^2\), the common nonzero diagonal ceiling is \((k+1)^2+1\), and the arbitrary diagonal ceiling is \((k+1)(k+2)\). These are three different sparsity patterns; counting the diagonal in the support gives different bounds.

## 1. Upper bound: eliminate the unknown diagonal before taking a determinant

Throughout, the grade of a rooted tree is its order minus one. Write \(\mathbf c=A\mathbf1\) and \(C=\operatorname{diag}(\mathbf c)\). For \(j\ge0\), set
\[
 \mathbf v_j\coloneqq A\mathbf c^{\odot(j+1)}
                           -CA\mathbf c^{\odot j}.
\tag{3}
\]
Both terms are Butcher weight vectors of grade \(j+2\). At stage \(i\), the diagonal cancels identically:
\[
 (\mathbf v_j)_i
  =\sum_{l<i}a_{il}(c_l-c_i)c_l^j .
\]
Consequently the \((k+1)\)-square matrix
\[
 T_i\coloneqq\bigl((\mathbf v_{r+s})_i\bigr)_{0\le r,s\le k}
\tag{4}
\]
is a sum of at most \(k\) outer products of the Vandermonde vectors \((1,c_l,\ldots,c_l^k)^T\), weighted by \(a_{il}(c_l-c_i)\). Its determinant is zero over an arbitrary ring: factor through \(R^k\), pad to square matrices with a zero column and zero row, and use multiplicativity of determinants.

Let \(\mathbf d\) be the column whose \(i\)th entry is \(\det T_i\), so \(\mathbf d=0\). Each determinant term expands into rooted sums of actual trees of the same grade
\[
 \sum_{r=0}^k(r+\pi(r)+2)=(k+1)(k+2)=E .
\]
Here \(\pi\) ranges over permutations. If the tableau had order at least \(E+1\), every such tree would be paid, and its elementary weight would equal the integral of its exact polynomial stage profile. In that profile, extension is integration from zero and rooted sum is multiplication. Therefore (3) corresponds to
\[
 \frac{x^{j+2}}{j+2}-x\frac{x^{j+1}}{j+1}
       =-\frac{x^{j+2}}{(j+1)(j+2)} .
\]
Taking the determinant, the factors of \(x\) give grade \(E\), hence
\[
 \mathbf b^T\!\mathbf d
  =\frac{(-1)^{k+1}}{E+1}\det H',
 \qquad
 H'\coloneqq\left(\frac1{(r+s+1)(r+s+2)}\right)_{0\le r,s\le k}.
\tag{5}
\]

The determinant in (5) is a unit under the paid integer denominators, as follows directly from two Vandermonde matrices. Put \(n=k+1\), and form the monic polynomials
\[
 P(Z)\coloneqq\prod_{\ell=0}^{n}(Z+\ell+1),\qquad
 Q_s(Z)\coloneqq
 \prod_{\substack{0\le\ell\le n\\\ell\notin\{s,s+1\}}}(Z+\ell+1)
 \quad(0\le s<n).
\tag{6}
\]
Each \(Q_s\) has degree \(n-1\). If \(B\) is their coefficient matrix in degrees \(0,\ldots,n-1\), evaluating them at \(-1,\ldots,-n\) gives a lower bidiagonal matrix: the only possible nonzero entries in row \(r\) are at columns \(r,r-1\). Its diagonal consists of products of nonzero integer differences, all units. The Vandermonde evaluation matrix at these points has unit determinant, so \(\det B\) is a unit. Evaluating instead at \(0,\ldots,n-1\) gives
\[
              V B=\operatorname{diag}(P(0),\ldots,P(n-1))H',
\]
where \(V\) is again a Vandermonde matrix with unit determinant. All \(P(r)\) are units, because their factors are positive integers at most \(2n\le E+1\). Thus \(\det H'\) is a unit. Equation (5) contradicts \(\mathbf d=0\) in a nonzero ring. This proves the upper bound \(p\le E\). The usual chain condition also forces \(p!\) to be a unit.

The argument applies more generally whenever each row involves at most \(k\) distinct predecessor clocks other than its own clock, after grouping coefficients and discarding zero weighted differences. If an unrestricted tableau has order \(p>E\), the same determinant multiplied by \(\mathbf c^{\odot j}\) gives
\(\mathbf b^T C^j\mathbf d=(-1)^{k+1}\det H'/(E+j+1)\) for \(0\le j<p-E\). The unit shifted Hilbert moment matrix then forces at least \(\lceil(p-E)/2\rceil\) distinct clocks on the support of \(b_i d_i\), and at least \(\lfloor(p-E)/2\rfloor\) nonzero such clocks by using one additional clock factor. This is a local density necessity, not a total-stage minimum.

## 2. The weighted moment lemma with an extra weight per factor

We first extend a purely polynomial result from the ERK sparsity proof. Let \(S\) be a commutative ring with \(g!\) a unit and \(M\) any \(S\)-module. Give \(U_j\) weight \(j+q\), where \(q\ge1\) is an integer. The substitution
\[
                   U_j\longmapsto\sum_{\alpha=1}^k a_\alpha x_\alpha^j
\tag{7}
\]
is injective on the \(M\)-coefficient polynomials of weighted degree at most \(g\) whenever
\[
                         g<(k+1)(k+q).
\tag{8}
\]

Indeed, separate by the ordinary number \(r\) of moment factors, since (7) is homogeneous of degree one in the amplitudes. For the component \(G_r\) take the coefficient of \(a_1\cdots a_r\) after substitution with \(r\) atoms. This is its symmetric polarization \(f(Y_1,\ldots,Y_r)\), of degree at most \(g-qr\). It is injective in \(G_r\): a source monomial with multiplicities \(e_j\) has a disjoint orbit of exponent tuples, with each coefficient multiplied by the unit \(\prod_j e_j!\). A \(k\)-atom identity makes \(f\) vanish under every grouping into at most \(k\) variables, by collecting the \(r\) amplitudes in each group.

If \(r\le k\), the singleton grouping gives zero directly. If \(r\ge k+1\), (8) gives \(\deg f<k(k+1)\). The symmetric diagonal-arrangement lemma from the explicit proof then makes \(f=0\): on every grouping into \(k+1\) variables the first partials vanish on each pair diagonal by symmetry and division by the paid group size, so the grouped polynomial is divisible by the squared Vandermonde of degree \(k(k+1)\); the same argument successively increases the number of groups. All divisions by variable differences use their monic regularity on module polynomials. This proves (7)–(8) without a field assumption. Constants and \(k=0\) are immediate.

In this proof we need the case \(q=2\), whose first forbidden weight is precisely \(E\). We also need a constrained amplitude version:
\[
                   U_j\longmapsto\sum_{\alpha=1}^k a_\alpha x_\alpha^{j+1}.
\tag{9}
\]
It is equally injective under the same weight-\((j+2)\) bound. To see this, in (7) replace the amplitudes \(w_\alpha\) by \(a_\alpha x_\alpha\). This latter substitution in module polynomials is injective: the coefficient of each amplitude monomial \(\prod a_\alpha^{m_\alpha}\) is its old coefficient polynomial multiplied by \(\prod x_\alpha^{m_\alpha}\), which just shifts exponent tuples and cannot kill a nonzero module coefficient. Thus a zero polynomial under (9) already vanishes under the unrestricted (7).

## 3. Stronger profile induction with an arbitrary polynomial operator

The difficulty in proving attainment is the same-stage diagonal term. Restricting lower-degree profiles to the exact integration model alone loses information: the off-diagonal moment determinant already obstructs that particular replacement at grade \((k+1)^2\), and varying the diagonal does not remove all its later polynomial consequences. The stronger induction below retains arbitrary degree-raising polynomial operators, which leaves their constant coefficients as independent local moments. This is the essential distinction from the common-diagonal proof.

Fix \(S,M,g\) as in §2, with \(g<E\). A feasible stage profile consists of all actual Butcher weight-vector components through grade \(g\) at some stage of some finite lower triangular tableau over \(S\) with at most \(k\) strict predecessors per row. There is no restriction on its own diagonal.

Let \(J\) be any \(S\)-linear operator on polynomials through degree \(g-1\) whose output on degree at most \(j\) has degree at most \(j+1\). Thus its coefficients can be assigned arbitrarily in the formulas
\[
         J(X^j)=\sum_{m=0}^{j+1}L_{mj}X^m,\qquad 0\le j<g .
\tag{10}
\]
Define the polynomial model of an actual rooted tree recursively, by
\[
 P_\bullet(J,X)=1,\qquad
 P_{t\triangleleft u}(J,X)=P_t(J,X)\,J(P_u(J,X)).
\tag{11}
\]
Its degree in \(X\) is at most the tree grade. In particular the model of a rooted sum is the product of the two model polynomials. For the ordinary integration operator \(J(X^j)=X^{j+1}/(j+1)\), (11) is the usual exact-flow model \(X^{|t|-1}/F_t\), where \(F_t=t!/|t|\) is the forest factorial.

**Identity lemma.** If a finite \(M\)-coefficient linear combination of actual tree weights through grade \(g<E\) vanishes at every feasible stage profile, then the corresponding combination of \(P_t(J,\xi)\) is zero for every operator (10) and every \(\xi\in S\).

We prove this by induction on \(g\). At grade zero evaluate at any one-stage tableau; the only tree weight is one.

For the induction step, append a row with diagonal \(\gamma\) and \(k\) arbitrarily chosen predecessor profiles on disjoint lower triangular blocks, using coefficients \(a_\alpha\). The weight at the new stage of a tree with root children \(u\) is the product of factors
\[
                 \gamma\,w_u+\sum_\alpha a_\alpha w_u^{(\alpha)},
\tag{12}
\]
where \(w_u\) is its own stage weight and \(w_u^{(\alpha)}\) is the weight at predecessor \(\alpha\). This is a recursion on tree grade, not an implicit circular definition of a tree weight.

On fully expanding the self-stage terms in (12), the sum of grades of the predecessor tree weights in any one slot is at most \(g-1\). For a root child of grade \(h\), the predecessor contribution has grade \(h\), and the self contribution recursively uses predecessor products of grade at most \(h\); summing over the children gives the original tree grade minus their positive number. Products in one slot are rooted sums, so a linear combination of them is a tree identity through grade \(g-1\) in that slot, with all other slots and scalar coefficients fixed.

By the induction hypothesis we may therefore replace each predecessor slot by the model profile \(P_u(J,x_\alpha)\), for an arbitrary operator (10) and arbitrary \(x_\alpha\in S\), one slot at a time, preserving the zero identity. The induction hypothesis uses the restriction of this same \(J\) to the smaller degree budget. Later slots can be replaced after earlier ones because the model values are now simply fixed scalars, and the remaining grade bound is unchanged.

### 3.1. Parameterize the constant coefficient of the operator

We first prove the assertion at \(\xi=0\). In (10) impose
\[
 \begin{split}
   L_{00}&=c,\\
   L_{0j}&=\sum_{\alpha=1}^k a_\alpha x_\alpha^j\qquad (1\le j<g),
   \qquad \gamma=c-\sum_\alpha a_\alpha,
 \end{split}
\tag{13}
\]
where \(c\) is arbitrary and **all other coefficients** \(L_{mj}\), \(m>0\), remain arbitrary. For every polynomial \(Q\) of degree less than \(g\), this is exactly the formula
\[
                J(Q)(0)=\gamma Q(0)+\sum_\alpha a_\alpha Q(x_\alpha).
\tag{14}
\]
The constant polynomial verifies the first line of (13), and \(X^j\), \(j>0\), verifies the second. Thus if the replaced predecessor profiles are \(P_u(J,x_\alpha)\), induction in (12) shows that the new row weights are precisely \(P_t(J,0)\), using (14) at each child. In particular the assumed identity vanishes at every parameter assignment (13).

Unlike in the fixed-diagonal argument, \(c\) is an independent local parameter, since \(\gamma\) can be chosen as in (13). There is no degree-zero off-diagonal moment among the constrained variables.

### 3.2. The polynomial degree budget makes all remaining constraints injective

Regard the entries \(L_{mj}\) in (10) as independent indeterminates. Each application of \(J\) in (11) introduces one entry of \(L\), so \(P_t(J,X)\) has ordinary degree \(|t|-1\) in those entries. Give \(X\) weight one and give
\[
                      \operatorname{wt}(L_{mj})=j+1-m\ge0 .
\tag{15}
\]
Applying (10) to a monomial in \(X\) raises the combined weight by one, and multiplication adds weights. Thus (11) is homogeneous of combined weight \(|t|-1\). Evaluating at \(X=0\) leaves polynomials of weighted degree at most \(g\) and ordinary degree at most \(g\).

Let \(G(\mathbf L)\) be the \(M\)-coefficient polynomial expressing the original tree combination at zero. Regard its variables \(U_j=L_{0,j+1}\), \(0\le j<g-1\), as the moment variables, of weight \(j+2\) by (15). Its coefficients are polynomials in \(c=L_{00}\) and all \(L_{mj}\) with \(m>0\), with coefficients in \(M\). They form another \(S\)-module. Since all other weights are nonnegative, the weighted degree in the \(U_j\) is at most \(g\).

Under (13), \(G\) vanishes for all scalar assignments of \(a_\alpha,x_\alpha,c\) and the remaining \(L\) entries. The resulting polynomial has degree at most \(g\) in each variable: for the unconstrained entries this follows from ordinary degree, for amplitudes from the number of moment factors, and for clocks from the sum of moment indices bounded by their weights. It is therefore the zero polynomial, using the integer grid \(\{0,\ldots,g\}\) in each variable and the unit Vandermonde interpolation lemma. This remains valid for coefficients in \(M\), including torsion modules.

But the substitution on its \(U_j\) is precisely (9). By §2 it is injective in this weight budget \(g<E\), with the other variables absorbed in the coefficient module. Hence \(G=0\) as a polynomial in all the independent entries \(L_{mj}\). This proves the original identity at \(P_t(J,0)\) for **every** operator (10), not only those satisfying (13).

Finally let \(\xi\in S\), and let \(\tau_\xi Q(X)=Q(X+\xi)\). Translation is an invertible degree-preserving linear map, so \(J^\xi=\tau_\xi J\tau_{-\xi}\) is still of form (10). Induction in (11) gives
\(P_t(J^\xi,X)=\tau_\xi P_t(J,X)\), and therefore \(P_t(J^\xi,0)=P_t(J,\xi)\). The zero-point result for \(J^\xi\) proves the assertion at every \(\xi\). This closes the induction over an arbitrary paid ring. \(\square\)

## 4. Module membership, universal attainment, and exact order

As in the explicit sparsity proof, let \(\mathcal T_g\) be the finite set of rooted trees through grade \(g\), and \(V_g\) the submodule of \(S^{\mathcal T_g}\) spanned by all feasible stage profile columns. Use the quotient module \(M=S^{\mathcal T_g}/V_g\), with coefficients the images of the coordinate basis vectors. Their linear combination of tree weights vanishes on every feasible profile by definition.

The identity lemma now gives actual membership of **every** polynomial-model profile column \( (P_t(J,\xi))_t\) in \(V_g\), over the original ring. In particular choose the ordinary integration operator, which needs only integers through \(g\) to be units. Its profile column is \( (\xi^{|t|-1}/F_t)_t\). In the quotient module, the polynomial
\[
                \sum_{t\in\mathcal T_g}\bar e_t X^{|t|-1}/F_t
\tag{16}
\]
is zero at every \(\xi\in S\), hence is identically zero by the same paid integer-grid interpolation. Taking a scalar linear moment assignment \(X^j\mapsto v_j\) coefficientwise in (16) gives
\[
                (v_{|t|-1}/F_t)_{t\in\mathcal T_g}\in V_g
                   \qquad(v_0,\ldots,v_g\in S).
\tag{17}
\]
This is genuine module membership, not merely membership after extending scalars to a field.

A finite linear combination of feasible stage profiles as in (17) is realized as an elementary-weight list: concatenate their finite tableaux in disjoint diagonal blocks, place the combination coefficients on the designated stages as output weights, and give all other stages zero output weight. Every row still has at most \(k\) strict predecessors, its own diagonal is unchanged, and all weights through grade \(g\) are as prescribed.

For \(p\le E\), work over \(S=\mathbb Z[1/p!]\). If \(p=E\), choose \(g=p-1<E\) and the moments \(v_j=1/(j+1)\). Formula (17) yields every order equation through \(p\), and §1 excludes higher order. If \(p<E\), choose \(g=p<E\), with the same moments through \(p-1\) and \(v_p=0\). This again gives ordinary order at least \(p\), but the order-\((p+1)\) bush has elementary weight zero, hence its denominator-cleared order residual is \(-1\). This fails in every nonzero ring, without requiring \((p+1)!\) to be a unit. The chosen higher profile budget needs only forest factorials through grade \(p\). Specialization \(S\to R\) preserves the order equations, can only decrease support, and preserves exact order by the upper bound or the \(-1\) residual. This proves (2).

A finite construction algorithm is available as in the ERK proof. Unfold the strict predecessor edges of a stage to depth \(g\) in the complete \(k\)-ary dependency tree, copying repeated predecessors and padding absent edges by zero. Keep its diagonal coefficient at every node. Self extensions are handled by recursion in tree grade; strict extensions reduce the remaining depth. Thus all profiles through grade \(g\) are reproduced by that fixed block, with independent scalar variables for its diagonals and strict edges. Each profile coordinate is a homogeneous polynomial of its grade in these variables. Interpolation on the integer grid \(\{0,\ldots,g\}\) shows that finitely many integer blocks span \(V_g\). Solving the target system over the localization by integer normal form and paid denominators gives a finite exact search. No competitive stage-count bound is claimed.

The new lower argument uses broad *polynomial models* only as an algebraic device for proving the span. It does not make an analytic convergence claim, and the attaining tableaux are ordinary finite DIRK methods, with no derivatives or changes to the RK order conditions.

## Exact replay and a small-order concrete witness

Run `node verify.js` for the standalone exact-arithmetic checks. The script verifies the weighted Hilbert factorization through size fourteen; the constrained-amplitude monomial shift and exact determinant cancellation for \(k=1,2,3\); the corresponding coefficient ranks modulo a paid prime as finite controls; all ordinary and weighted monomials of the arbitrary-\(J\) profiles through grade five; and 4,352 exact integer comparisons for the self-stage and translation identities. The algebraic proof, not the modular rank controls, establishes the all-ring theorem.

It also independently constructs an order-six tableau with **one strict predecessor per row**, already of lower bandwidth one. In the universal path-polynomial model with independently varying diagonals, all 37 tree-profile coefficient columns through grade five admit triangular integer minors with diagonal one. The script solves these unit triangular systems, then uses finite-difference coefficient extraction and scalar grade interpolation with denominators dividing powers of \(6!\). Equal path blocks are combined and irrelevant suffixes pruned. The resulting witness consists of 280 disjoint path blocks and 735 stages; all 37 order conditions are checked over exact rational numbers, and every denominator has prime factors at most five. It is consequently a concrete universal paid-ring order-six witness and is automatically exact order six by §1. This deliberately simple finite interpolation construction is not a minimum-stage or numerically recommended method.
