# Sharp narrow-band RK order ceilings and the contrast with column support

Status: general mathematical proof with finite combinatorial coefficient certificate, independent audit and exact replay passed. No Lean compilation. This extends the all-ring [ERK row-sparsity](../erk-sparse-row-sharp-all-orders) and [common-diagonal row-sparsity](../sdirk-sparse-row-sharp-all-orders) theorems to the chronology restriction of lower bandwidth one and two. The stage numbers in the construction are not claimed minimal.

A tableau has lower bandwidth \(k\) here if it is lower triangular and \(a_{ij}=0\) whenever \(i-j>k\). The diagonal, if any, is not counted in \(k\). This is a stricter structural condition than having at most \(k\) nonzero strict predecessors in each row.

**Theorems over every nonzero commutative unital ring \(R\).**
- ERK of lower bandwidth one has sharp ordinary order ceiling \(4\); of bandwidth two, sharp ceiling \(9\).
- Strict SDIRK of lower bandwidth one has sharp ceiling \(5\); of bandwidth two, sharp ceiling \(10\).
- DIRK (varying diagonals) of lower bandwidth one has sharp ceiling \(6\), using the independently proved all-order varying-diagonal row theorem. For bandwidth two its ceiling is at least \(10\) and at most \(12\); no sharp varying-diagonal bandwidth-two result is claimed here.
- Every positive exact order up to its respective ceiling is attainable if and only if its factorial is a unit in \(R\); universal coefficients lie in \(\mathbb Z[1/p!]\). At the two strict SDIRK ceilings the diagonals are necessarily \(1/5\) and \(1/10\), respectively, and these values are attainable.
- In contrast, a bound of **one strict successor per stage** (at most one strict off-diagonal nonzero in each column) does not lower the attainable ordinary orders of any of ERK, DIRK, strict SDIRK. It can also be imposed together with a physical row-support bound without changing those unrestricted-stage row ceilings. This is a different pattern from fixed bandwidth.

The upper bandwidth ceilings are immediate from the previous row-support theorems. The new part is attainment despite the chronological restriction. For bandwidth two, the proof uses a small finite exact integer coefficient calculation across the rooted trees through grade nine. It is not merely a numerical rank or a finite-field extrapolation.

## 1. Column support and bandwidth one: exact unrolling

Take any finite lower triangular tableau. For each stage with nonzero output weight, make a separate block consisting of a root copy of that stage and separate copies of the strict predecessor stages appearing in its row; recursively copy their strict predecessors, without sharing any copy between two ancestors. This terminates because strict predecessor indices decrease. Arrange the copies before their parent; each copy retains the original row coefficients directed to its copied predecessors, and its original diagonal coefficient. Put the original output weight on each root and zero on the other copies.

If the original output is identically zero and a nonempty tableau is required, retain one dummy stage with zero output (and the same common diagonal if applicable). Every copied stage has precisely the original Butcher weight at every rooted tree: induct on the tree size, because the weight at a parent uses only smaller child trees, including for its self-diagonal contribution. Alternatively for ERK one may also induct on chronological stage index. Thus the new tableau has the same *entire* elementary-weight series. Every strict nonzero in a column now leads to its unique parent, so each column has at most one strict nonzero; each row uses the same number of strict predecessors as before. The root of each block goes to the output rather than to another stage; even if output use is counted in addition to strict successors, each copy is used at most once. If the original common diagonal is nonzero, it stays the same on every copy. This proves the column assertion and preserves the ordinary order and the scalar stability function. It does not preserve stage count or claim finite-precision equivalence.

When every row has at most one strict predecessor, each unrolled block is a path. Order its vertices consecutively along the path, and concatenate the disjoint blocks. Strict nonzeros now connect only consecutive stages; the lower bandwidth is one. Thus the exact ERK and strict SDIRK one-predecessor row theorems already prove the claimed bandwidth-one ceilings and all paid-ring attainments, without a new order argument. The same unrolling observation applies to [DIRK with varying diagonals](../dirk-sparse-row-sharp-all-orders) and one strict predecessor per row. Its row ceiling is \((1+1)(1+2)=6\) and is attainable over every appropriately paid ring; the path unrolling therefore gives precisely the bandwidth-one varying-diagonal ceiling.

## 2. The universal banded polynomial of a single stage

Let \(k,g\ge1\). For all trees of grade at most \(g\), consider the last stage of one explicit banded block of \(kg+1\) stages. Give each allowed strict entry an independent variable. Index those needed for a tree weight by backward distance \(d\ge0\) of the stage from the last one, and strict step length \(h=1,\ldots,k\); write the variable as \(X_{d,h}\). An edge of length \(h\) goes from distance \(d\) to \(d+h\). No path needed through grade \(g\) goes beyond distance \(kg\).

For the leaf the polynomial is \(P_\bullet=1\). For a tree \(t\) with root children \(u\), the exact last-stage Butcher weight is the integer polynomial
\[
 P_t(X)\coloneqq
 \prod_{u\text{ at root of }t}
       \left(\sum_{h=1}^{k} X_{0,h}\,\mathcal S_h P_u(X)\right),
\tag{1}
\]
where \(\mathcal S_h\) replaces every \(X_{d,j}\) by \(X_{d+h,j}\). This is just the usual \(\Phi\) recursion on the band matrix. Each polynomial is homogeneous of degree equal to its tree grade (one factor per tree edge). The root-polynomial calculation includes all nonplane rooted trees; for the reviewed ordered literal syntax, reordering root children gives the same weight and factorial, so grouping by the unordered child multisets leaves exactly the same order conditions.

If one uses general module coefficients on the trees, then a vanishing identity on all root profiles of these blocks is equivalent to the associated polynomial identity. Indeed its degree in each scalar variable is at most \(g\); evaluation on the grid \(\{0,\ldots,g\}\) is injective for coefficients in any module over a ring with \(g!\) a unit, by the earlier unit Vandermonde lemma. All evaluated blocks are actual lower bandwidth-\(k\) tableaux. Conversely their vector of all tree weights is a polynomial vector, so integer-grid interpolation expresses each of its coefficient vectors as a scalar combination of actual last-stage profiles with only the paid integer inverses. This explains why an exact coefficient-matrix minor is an all-ring existence certificate.

## 3. Exact coefficient certificate for bandwidth two

Set \(k=2\). The accompanying exact replay computes all the polynomials (1) through grade nine by the integer child-list recursion. To specify the calculation compactly, encode a monomial \(\prod X_{d,h}^{\alpha_{d,h}}\) by the nonnegative integer
\[
                \sum_{d,h}\alpha_{d,h} B^{\,2d+h-1},
\tag{2}
\]
where \(B=10>9\). Multiplying monomials adds their codes (no carries since the total grade is at most nine). The shift \(\mathcal S_h\) multiplies a code by \(B^{2h}\), and multiplication by \(X_{0,h}\) adds \(B^{h-1}\). Thus extension and root products in (1) are exact finite dictionary operations on integer coefficients. The same recipe enumerates each tree by its sorted multiset of already enumerated child indices with the required total order. The replay independently checks sample evaluations of (1) against actual banded matrices, not just the encoded polynomials.

### 3.1. All coefficients through grade eight are recoverable

For a fixed grade, form the coefficient matrix whose columns are the \(P_t\) and whose rows are monomial coefficients. We seek a diagonal-unit triangular submatrix. The replay repeatedly selects a row with exactly one nonzero entry among the still-unselected columns, records it, and deletes that column from consideration. It checks the triangular pattern again against the **original** integer polynomials. This establishes a unit minor, not just independence over a field.

The exact results are:
| Grade | Number of trees | Columns recovered | Nonzero diagonal factors |
|---:|---:|---:|---|
| 0 | 1 | 1 | 1 |
| 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 1 |
| 3 | 4 | 4 | 1 |
| 4 | 9 | 9 | 1, 2 |
| 5 | 20 | 20 | 1, 2 |
| 6 | 48 | 48 | 1, 2 |
| 7 | 115 | 115 | 1, 2 |
| 8 | 286 | 286 | 1, 2 |

All these factors are units under the relevant grade factorial (factor 2 occurs only from grade four). It follows that an identity through any of these grades, with coefficients in **any module** over the paid ring, has every coefficient zero. To see this directly, the selected monomial row first forces the unique as-yet-unresolved coefficient to vanish by its unit scalar; repeat. Homogeneous grades may be separated.

Equivalently the evaluation span contains the full tree-coordinate module, not just the exact-flow curve. This is the useful stronger property of this small-band case.

### 3.2. The grade-nine kernel consists of three determinant identities

There are 719 trees of grade nine. Write \(\mathbf u^{(0)}=(\mathbf1,\mathbf c,\mathbf c^{\odot2})\) and \(\mathbf u^{(1)}=(\mathbf1,\mathbf c,A\mathbf c)\), viewed as lists of three Butcher weight vectors of respective grades \(0,1,2\). For each pair \((e,f)=(0,0),(0,1),(1,1)\), consider the tree expression
\[
 \mathcal D_{ef}(A)_i\coloneqq
 \det\left[
       (A(\mathbf u_r^{(e)}\odot\mathbf u_s^{(f)}))_i
      \right]_{0\le r,s\le2}.
\tag{3}
\]
In this display \(\mathbf c=A\mathbf1\) and \(\mathbf u^{(e)}\) are evaluated from the same \(A\). Each term is a rooted sum of three extensions, of total grade \(9\). The entire expression vanishes pointwise for any matrix using at most two nonzero total row entries, by its rank-two factorization. In particular it is a polynomial identity for (1). The three expressions correspond to definite integer tree combinations (six signed permutation terms each).

Their linear independence is especially simple. Take the three grade-nine trees consisting of three root children of order three, with respectively zero, one, or two of those children the tall tree of order three (the other children are the two-leaf bush). These are the three anti-diagonal determinant terms of (3). In each determinant a term with all three child trees of order three can only come from the reverse permutation \(r+\pi(r)=2\). The coefficients of the three selected trees in the three determinant combinations are therefore the diagonal matrix \(-I_3\). Consequently any module identity can be reduced by these three determinant expressions to one whose coefficients on the three selected trees are zero.

The replay then checks injectivity on the other 716 columns. The same singleton elimination recovers 712 of them with factors only \(1,2,4\). On the remaining four columns, in the deterministic order recorded by the replay, the residual matrix contains the rows
\[
 \begin{pmatrix}
 1&1&1&1\\
 1&1&0&0\\
 0&0&2&1\\
 1&0&0&1
 \end{pmatrix}.
\tag{4}
\]
Its determinant is \(-1\), so the remaining equations uniquely force all four unresolved coefficients to vanish over any ring. The replay verifies the presence of all four rows after the preceding elimination and their exact entries from the original polynomials. Thus all remaining coefficients vanish under the paid grade-nine integers, for arbitrary modules. This proves
\[
 \ker\left((v_t)_{|t|-1=9}\mapsto\sum_t v_t P_t\right)
           =\left\{\sum_{(e,f)}m_{ef}\mathcal D_{ef}:m_{ef}\in M\right\}.
\tag{5}
\]
The notation on the right denotes their integer tree-coefficient vectors. No numerical rank estimate is involved, and no assumption of characteristic zero or torsion-freeness is required.

## 4. Explicit and common-diagonal banded attainment

For ERK, the injectivity in §3.1 and the integer-grid coefficient extraction prove that every tree-weight target through grade eight is realized as a finite scalar combination of actual banded last-stage profiles. Take disjoint blocks with those combination weights on their last stages. Strict predecessors stay within each block; there are no cross-block entries, so concatenation is still lower bandwidth two. Work over \(S=\mathbb Z[1/p!]\) and specialize to the given ring.

For \(p=9\), choose the ordinary target \(1/t!\) through order nine (grade eight); the earlier two-predecessor row ceiling forbids order ten. For \(1\le p\le8\), use grade budget \(p\), choose all weights through order \(p\) as \(1/t!\) and all trees of grade \(p\) with weight zero. The next bush residual is \(-1\), so exactness holds even when \((p+1)!\) is not a unit. This proves every explicit paid-ring order up to nine.

For a prescribed common diagonal \(\gamma\), use the same banded block with \(A=\gamma I+N\), where the allowed strict variables are those of \(N\). The weight polynomial of a tree of grade \(j\) has degree at most \(j\) in the strict variables, and its leading homogeneous degree-\(j\) part is exactly \(P_t(N)\) of (1). Indeed each matrix-coefficient occurrence is either a strict variable or the scalar diagonal; the terms of degree \(j\) use only strict variables. This also follows directly from the smaller-child recursion. Consequently an identity with module coefficients through grade at most eight first has its highest-grade coefficients zero by §3.1, then all lower ones by descent. Integer-grid interpolation gives full profile span for every fixed \(\gamma\) through grade eight.

At grade nine, the top homogeneous part of any stage identity is a module combination of the three determinant coefficient vectors in (5). For each pair \((e,f)\), form the actual expression with the diagonal removed only in the outer factors:
\[
 \mathcal E_{ef}^{\gamma}(A)_i\coloneqq
 \det\left[
       ((A-\gamma I)(\mathbf u_r^{(e)}\odot\mathbf u_s^{(f)}))_i
      \right]_{0\le r,s\le2}.
\tag{6}
\]
It vanishes for any common-diagonal matrix with at most two strict predecessors in each row. Its expansion in the ordinary tree weights has grade at most nine; the top-grade tree combination is exactly (3), since every selection of the scalar \(-\gamma I\) instead of the extension lowers the grade. Subtract the corresponding module multiples of (6) from the assumed identity. The remainder has grade at most eight and is still an actual banded stage identity, hence is zero. This proves that the full common-diagonal banded profile identity space through grade nine is generated by the three expressions (6), for module coefficients.

On the exact reference curve the two possible third basis values are \(x^2\) and \(x^2/2\); the other two values are \(1,x\). Thus under reference substitution, the determinant (6) is a row/column scaling by a power of \(1/2\) of the offdiagonal moment determinant in the common-diagonal row theorem. Its reference polynomial is consequently a unit multiple of
\[
                              x^9-9\gamma x^8,
\tag{7}
\]
with no other obstruction (the first determinant's coefficient is the unit Hilbert determinant). Therefore a reference-shaped moment list through grade nine is realizable by the banded stage profiles whenever \(v_9=9\gamma v_8\).

For precision concerning the last existence statement, take the quotient of the free tree-coordinate module by the span of the banded last-stage profiles, and use the standard basis images as module coefficients in the identity argument above. Their formal combination vanishes on all profiles. Its reference polynomial is a module multiple of (7). Applying the scalar coefficientwise moment map \(x^j\mapsto v_j\) with the stated relation gives zero in the quotient, exactly the desired span membership. This proof over rings does not infer membership merely from checking residue fields.

For strict SDIRK at order ten, work over \(\mathbb Z[1/10!]\), choose \(\gamma=1/10\) and \(v_j=1/(j+1)\), \(0\le j\le9\). The relation holds, and the resulting disjoint common-diagonal banded blocks inherit all the ordinary order conditions. The strict two-predecessor ceiling excludes order eleven. For \(p\le8\), use the full span through grade \(p\), choose \(\gamma=1\), the desired weights through order \(p\), and zero grade-\(p\) targets. For \(p=9\) choose \(\gamma=1\) with the exact order conditions through grade eight. Any order ten would force \(10\gamma=1\); this is impossible when \(\gamma=1\), since 9 is a unit in the nonzero paid ring. Thus it is exactly order nine. Specialization preserves the nonzero common diagonal, all exact-order conditions and the next-order obstruction. This proves the bandwidth-two strict ceiling and every lower paid order.

## 5. Construction size and scope

Only a finite number of integer-grid evaluations of blocks of size \(2g+1\) are required (with prescribed common diagonal when used). The coefficient proof and quotient proof are finite module membership arguments, and their blocks can be placed disjointly. No close-to-minimal stage count is claimed; a deterministic finite interpolation or the preceding integer-lattice algorithm can extract explicit output weights. In particular the result is an order ceiling for a structural pattern with arbitrarily many stages, not a tightening of the ordinary minimum-stage table.

The width-two proof uses a finite verified coefficient certificate. It is not a general assertion that all fixed bandwidths have the unrestricted row-support ceiling. Wider bands include the two-band constructions and obey their respective general row-support upper bounds; the possible additional chronological restrictions at higher weights require separate proof. The same caution applies to DIRK with varying diagonals and a bound only on strict predecessor count. The path unrolling transfers any one-strict-predecessor DIRK row result to bandwidth one, but it does not turn a branching row bound into a same-width chronological band in general.

The column-support theorem is independent of the bandwidth claims: unrolling branching predecessor trees may increase bandwidth. It shows that restricting how many successors use a slope has a very different ordinary-order effect from restricting how many predecessors a row can use. Neither this column operation nor the signed interpolation constructions claim numerical stability or small storage.
