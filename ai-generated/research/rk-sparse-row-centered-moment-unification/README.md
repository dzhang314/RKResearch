# A single centered-moment proof of all three sharp sparse-row order ceilings

Status: independently peer-audited unified mathematical proof. The underlying ERK, common-diagonal SDIRK and variable-diagonal DIRK theorems were established and accompanied by exact arithmetic replays separately. This note gives a common proof architecture and simplifies the variable-diagonal determinant. It is not a new Lean proof and does not duplicate those replays.

## The statement

Let \(R\ne0\) be a commutative ring with identity. Say that a lower-triangular RK tableau has row cap \(k\) if at most \(k\) entries strictly below the diagonal in each row are nonzero. Set
\[
       D\coloneqq(k+1)^2,\qquad E\coloneqq(k+1)(k+2).
\tag{1}
\]
The exact attainable positive orders are respectively
\[
\begin{array}{c|c}
\text{class}&\text{exact order }p\text{ attainable precisely when}\\\hline
\mathrm{ERK}&p\le D,\ p!\in R^\times\\
\mathrm{strict\ SDIRK}&p\le D+1,\ p!\in R^\times\\
\mathrm{DIRK}&p\le E,\ p!\in R^\times .
\end{array}
\tag{2}
\]
Here strict SDIRK means one common nonzero diagonal coefficient, and DIRK allows zero diagonal entries. For each allowed \(p\), a finite tableau exists already over \(\mathbb Z[1/p!]\), and hence specializes to every allowed \(R\). We impose no stage-count bound. The proof first proves the upper bounds using moment determinants, then proves their completeness using a low-degree polynomial identity lemma.

## 1. Upper bounds from the same centered moments

Write \(\mathbf c=A\mathbf1\). The centered stage moments are the vectors
\[
 \mathbf M_j\coloneqq
       \sum_{r=0}^j \binom jr (-\mathbf c)^{\odot(j-r)}
                              \odot A\mathbf c^{\odot r},
 \qquad (\mathbf M_j)_i=\sum_\ell a_{i\ell}(c_\ell-c_i)^j .
\tag{3}
\]
The grade of each term is \(j+1\). In the exact-flow polynomial model, the weight-vector stage profile at clock \(x\) is
\[
                        M_j^*(x)=\int_0^x(t-x)^j\,dt
                                 =\frac{(-1)^j x^{j+1}}{j+1}.
\tag{4}
\]
The order-\(p\) conditions imply that applying the output row to any linear combination of products of weight vectors of grade at most \(p-1\) agrees with integrating its reference polynomial over \(0\le x\le1\). This is just the rooted sum and the elementary weight formula, with no new assumption about the tableau. All denominators used at grade \(p-1\) are paid by \(p!\), which is a unit in any order-\(p\) tableau by the tall-tree condition.

For a fixed common diagonal \(\gamma\), including the explicit case \(\gamma=0\), let
\[
 U_0=M_0-\gamma,\qquad U_j=M_j\ (j\ge1)
\tag{5}
\]
at each stage. Its sequence is the moment sequence of at most \(k\) strict predecessor atoms with signed amplitudes \(a_\ell\) and centered nodes \(c_\ell-c_i\). Thus
\[
                    \det(U_{r+s})_{0\le r,s\le k}=0
\tag{6}
\]
at every stage, by factoring the Hankel matrix through \(k\) columns. Its grade is at most \(D\). Its reference polynomial is
\[
 \det(U_{r+s}^*(x))
    =\det(H)\,x^{D-1}(x-D\gamma),\qquad
 H_{rs}=\frac1{r+s+1}.
\tag{7}
\]
Indeed, with \(S=\operatorname{diag}((-x)^r)\), the reference matrix is \(xSHS-\gamma \mathbf e_0\mathbf e_0^\top\). Expanding its determinant in that changed entry gives (7) using \((H^{-1})_{00}=(k+1)^2\). The latter is the value at zero of the reproducing kernel of polynomials through degree \(k\) for uniform integration on \([0,1]\): the shifted Legendre contribution of degree \(j\) is \(2j+1\), so the sum is \(D\). Equivalently it is a rational Hilbert-matrix identity. The Cauchy determinant formula makes \(\det H\) a unit whenever the needed factorial is a unit (its numerator and denominator factors are integers at most \(2k+1\)). Thus the identities transfer without any division by \(x\).

For ERK, order \(D+1\) would force the integral of (7) with \(\gamma=0\) to vanish, giving the contradiction \(\det H/(D+1)=0\). For fixed common diagonal, order \(D+1\) forces
\(\gamma=1/(D+1)\) by the same integral. Order \(D+2\) additionally forces the integral of \(x\) times (7) to vanish, but
\[
                 \frac1{D+2}-\frac{D}{(D+1)^2}
                    =\frac1{(D+2)(D+1)^2}
\]
is a unit. This proves the first two upper bounds, over the entire ring.

For arbitrary varying diagonal, discard the zeroth centered moment:
\[
                         U_j=M_{j+1}.
\tag{8}
\]
It is a \(k\)-atom moment sequence with amplitudes \(a_\ell(c_\ell-c_i)\), so the same determinant (6) vanishes. Its grade is \(E\). Its reference matrix is \(-x^2SH'S\) with \(H'_{rs}=1/(r+s+2)\), hence its reference determinant is
\[
                    (-1)^{k+1}\det(H')\,x^E.
\tag{9}
\]
Again the Cauchy determinant is a unit with the relevant factorial paid. Order \(E+1\) would force a unit multiple of \(1/(E+1)\) to vanish, proving the third upper bound. This uses one Hankel determinant with the constant moment removed, rather than a separate weighted determinant construction.

## 2. Why these are the first possible local polynomial identities

We need a module-valued moment identity lemma. Work over a commutative ring in which every integer up to \(g\) is a unit. Let \(M\) be any module over the ring. Give the formal moments \(U_j\) weight \(w+j\), with \(w\ge1\). Suppose a polynomial \(P\) with coefficients in \(M\), weighted degree at most \(g\), becomes identically zero upon substituting
\[
                         U_j\longmapsto\sum_{\alpha=1}^k
                                             a_\alpha y_\alpha^j .
\tag{10}
\]
Then \(P=0\) if \(g<(k+1)(k+w)\). At equality the kernel consists exactly of module multiples of \(\det(U_{r+s})_{0\le r,s\le k}\). The same assertion holds when each amplitude is constrained to equal \(a_\alpha y_\alpha\), since substituting that product into free-amplitude polynomials is injective on monomials.

Here is a proof that does not assume a field or a domain. Decompose \(P\) into components of ordinary degree \(r\) and weighted degree \(d\); under (10) their amplitude and node degrees remain separated. For one nonzero component, use \(r\) free atoms and take the coefficient of \(a_1\cdots a_r\). The resulting symmetric polynomial \(F(y_1,\ldots,y_r)\) has degree \(d-wr\). This polarization is injective: each ordered exponent tuple reads its original monomial coefficient multiplied by the factorials of its repeated-exponent multiplicities, which are units.

Identifying the \(r\) variables into at most \(k\) groups makes \(F\) vanish, since the amplitudes in a group can be added in (10). Choose a grouping with the smallest number \(m\) of groups for which its specialization \(H(x_1,\ldots,x_m)\) is nonzero. Necessarily \(r\ge m\ge k+1\). Identifying any two of these groups makes \(H=0\). In fact \(H\) is divisible by \((x_i-x_j)^2\) for every pair: on their collision, symmetry of \(F\) makes the two partial derivatives of \(H\) multiples \(n_i,n_j\) of the same partial derivative, where \(n_i,n_j\) are the group sizes. Their sum is zero by differentiating the identically zero collision polynomial. Since \(n_i+n_j\le r\le g\) is a unit, both derivatives vanish there. Polynomial division by a monic difference, or translation to the difference variable, now gives its square as a factor. These divisibilities combine over a module: after previously dividing by other difference factors, their product remains multiplication-injective on the next collision polynomial (each remaining factor is a nonzero monic difference up to sign); the same vanishing and first-derivative argument divides the quotient by the next square. Therefore
\[
        d-wr=\deg F\ \ge\deg H\ \ge m(m-1)\ \ge k(k+1).
\]
It follows that \(d\ge(k+1)(k+w)\). At equality \(r=m=k+1\), and \(F\) is a constant module coefficient times the squared Vandermonde. This is exactly the polarized coefficient of the Hankel determinant in (6), by its \(k+1\)-atom Vandermonde factorization. Injectivity of polarization proves the boundary statement.

This lemma also permits extra coefficient variables: apply it coefficientwise in those variables. In a weighted degree budget equal to the boundary, the multiplier of the Hankel determinant can depend only on weight-zero extra variables.

## 3. From local polynomial identities to actual stage profiles

Here is the common construction argument. Work over \(R_0=\mathbb Z[1/p!]\). Let \(V_g\) be the span, over \(R_0\), of all actual stage-profile vectors indexed by rooted trees of grade at most \(g\), obtainable by finite lower-triangular tableaux with the requested row cap and diagonal condition. Output weights are irrelevant to this span. Finite linear combinations can be realized as output rows by concatenating the finitely many source tableaux as disjoint blocks.

Introduce a general linear polynomial operator raising degree by at most one:
\[
 J(X^j)=\sum_{m=0}^{j+1} L_{mj}X^m,\qquad
                    \mathrm{wt}(X)=1,\quad
                    \mathrm{wt}(L_{mj})=j+1-m.
\tag{11}
\]
For the grade budget \(g\) only columns \(j<g\) are needed. Interpret extension of a tree by \(J\), rooted sum by multiplication, and the leaf by one. Its resulting polynomial \(\Phi_t^J(X)\) has degree in \(X\) at most the tree's grade and weighted degree equal to that grade. Its ordinary degree in the operator coefficients is at most that grade as well, since every edge contributes one application of \(J\).

Claim: below the relevant moment-map boundary, every profile \((\Phi_t^J(x))_{|t|-1\le g}\) belongs to \(V_g\), for every \(J\) and \(x\in R_0\). Translation reduces \(x\) to zero since conjugating by a polynomial translation preserves the class of degree-raising operators. At grade zero the constant leaf profile is actual.

Induct on grade. At grade \(g\), take the quotient module \(M=R_0^{\mathcal T_g}/V_g\), and let \(P(L)\) be the class of the general profile evaluated at zero, with formal coefficients \(L\). The induction hypothesis expresses every needed predecessor profile at a prescribed coordinate \(y_\alpha\) (through grade \(g-1\)) as a finite linear combination of actual predecessor profiles. The sum of the combination's coefficients is one because the leaf coordinate is one. For an appended row with \(k\) predecessor slots, its resulting profile is separately affine in each predecessor's profile vector: expand the rooted products, combine every repeated use of one slot by rooted sum, and use the leaf coordinate for an unused slot. A used slot has total grade at most \(g-1\), since at least one edge leads from the new row to it. Thus replacing each slot independently by that linear combination gives a linear combination of actual new stage profiles. Concatenating separate source tableaux for the slots ensures a valid strictly earlier stage for every predecessor. The same argument holds for an implicit self-diagonal term: expand recursively in tree order, since a self occurrence uses a strictly smaller tree, before consolidating predecessor slots.

For fixed diagonal \(\gamma\), the resulting row has exactly the formal root evaluation of \(J\) whenever
\[
 L_{00}=\gamma+\sum_\alpha a_\alpha,\qquad
 L_{0j}=\sum_\alpha a_\alpha y_\alpha^j\quad(j\ge1).
\tag{12}
\]
Indeed each child polynomial is evaluated at its prescribed predecessor coordinate or, for the diagonal term, at zero. All higher coefficients \(L_{mj}\), \(m\ge1\), are arbitrary. For variable diagonal, \(L_{00}\) is arbitrary and the current diagonal is \(L_{00}-\sum a_\alpha\); the other root coefficients are the same. Thus in the quotient \(M\), the polynomial \(P\) vanishes under the corresponding moment substitution on every choice of ring values.

This pointwise assertion is a polynomial identity even over the ring: in each variable after substitution the ordinary degree is at most \(g\), from the grade/ordinary degree bounds in (11). Evaluate on \(0,1,\ldots,g\) in each variable; the Vandermonde determinant of that grid is a unit and extracts all module coefficients. We use this only when \(g\le p\). Now apply the lemma in §2. In (12) give \(U_0=L_{00}-\gamma,\ U_j=L_{0j}\) weights \(j+1\); their boundary is \(D\). For variable diagonal give \(U_j=L_{0,j+1}\) weights \(j+2\); these use the constrained amplitudes in §2 and their boundary is \(E\). All additional variables have nonnegative weight. The polynomial class \(P\) is zero below the corresponding boundary, proving the induction claim for arbitrary \(J\).

At the fixed-diagonal boundary \(g=D\), the same argument, using the already proved lower grades, gives instead exactly
\[
                   P(L)=m\bigl((L_{j+1,j})_j\bigr)
                              \det(U_{r+s})_{0\le r,s\le k},
\tag{13}
\]
where \(m\) is a polynomial with coefficients in the quotient module. Only the displayed leading coefficients have weight zero. This follows from the equality case of §2, not from a classification of individual trees.

## 4. Exact-flow profiles and exact attaining orders

In centered coordinates about clock \(x\), take
\[
                      J_x f(X)=\int_{-x}^{X}f(Y)\,dY.
\tag{14}
\]
This is a polynomial operator of the form (11). Its reference rooted-tree profiles at zero are the usual exact-flow ones, \(|t|x^{|t|-1}/t!\). Its leading coefficients in (13) are \(1/(j+1)\), independent of \(x\); its constant coefficients are precisely (4). Below the boundary these profiles therefore belong to \(V_g\) for every \(x\). Since they are degree-\(g\) polynomials in \(x\), grid extraction also makes each of their coefficients belong to \(V_g\). Applying any ring-linear polynomial functional in \(x\) therefore preserves membership.

For attaining order \(p\), choose the functional on \(x^j\), \(j<p\), to be \(1/(j+1)\). It maps the exact-flow stage profile through grade \(p-1\) to the vector of exact elementary weights. This vector belongs to \(V_{p-1}\) whenever \(p-1\) is below the applicable boundary. In the fixed-diagonal maximum case \(p=D+1\), (13) instead says that the class of the reference profile is a fixed module element times the reference determinant (7), because the leading coefficients of (14) are fixed. For \(\gamma=1/(D+1)\) its uniform integral is zero. Thus the same target membership holds there as well. Choose any common diagonal \(\gamma=1\) at orders below the fixed-diagonal maximum. These diagonals are nonzero in every allowed ring.

To ensure exact rather than at-least order at smaller \(p\), include grade \(g=p\) (all its reference stage-profile denominators are still paid by \(p!\), since the root factorial cancels in \(|t|/t!\)). When \(p\) is below the moment-map boundary, choose the polynomial functional to match the first \(p\) moments and send \(x^p\) to zero. Then all order-\(p\) conditions hold, but the next bush elementary weight is zero and cannot satisfy its condition. For strict SDIRK at \(p=D\), use the boundary formula (13) and choose the same functional except send \(x^D\) to \(\gamma=1\): it annihilates \(x^{D-1}(x-D\gamma)\), so the full chosen target lies in \(V_D\). The next bush condition fails because \((D+1)\gamma-1=D\) is a unit. At each maximum order the proved upper bound excludes the next order automatically.

Finally membership in \(V_g\) is the existence of a finite linear combination of actual stage profiles, hence a finite concatenated tableau with the desired output row. All entries lie in \(R_0\), and all identities and the indicated nonzero next-condition failures specialize to any commutative nonzero ring with \(p!\) invertible. This proves (2), including the exact-order and coefficient-domain claims. No Archimedean property, positivity, algebraic closure, or numerical solving is used.
