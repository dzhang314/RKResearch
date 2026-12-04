# The fixed Lobatto eight-live-pair branch at real width 26 is impossible

Consider the maximal-midpoint real width-26 chart, \(f_8=11\), with nine numerical quadratic seed labels on eighteen physical seed sites, and eight living seed fibres. Suppose its unique pooled-dead seed pair does not contain the literal origin. Then this chart is impossible.

Use the exact original-coordinate [fixed Lobatto reduction](../erk16-width26-fixed-lobatto-aggregate-chronology/README.md). All nine seed fibres are opposite signed pairs; the dead pair is individually silent and its clock \(\chi\) is distinct from the eight living seed labels; those living labels are \(0\) and the seven proper nonzero order-nine Lobatto nodes. The literal terminal is the lone live offseed row at \(1\). The seven silent offseed axes span \(G\subset F_7\). The actual grade-six column \(\mathbf w\in F_6\) has nonzero signed pairing on each of the nine seed fibres, and with the true dead-pair indicator \(\mathbf v\) we have
\[
                         F_8=G+\mathbb R\mathbf v+
                                \mathbf w\,\mathbb R[X]_{\le2}(\mathbf c).
\]
In particular \(AG\subset F_8\). A positive living seed pair cannot close before six active seed clocks have first opened, by the previously verified primitive-clock constraints. Its closure is its later original physical member. The origin mate, at clock zero, can close at any point unless a separate chronological test is given. We do not import a closure condition on it.

This proof uses three paid primitive comparisons. The replay checks the finite root arithmetic for each comparison, and no floating estimates or numerical candidate assumptions are used.

## 1. The first five positive living openings force one quintic equation

Let \(a_1,\ldots,a_5\) be the first five distinct positive living seed clocks to open in actual physical order. Use \(w_i\) for the actual \(\mathbf w\)-coordinate at the corresponding first site \(a_i\), not an averaged quantity. At these original stage rows, if a polynomial \(p\) of degree at most seven vanishes at every preceding seed clock, then
\[
                       I_{a_i}(p)=w_i q_p(a_i),\qquad
               I_a(p)\coloneqq\int_0^a p(X)\,dX,\quad\deg q_p\le2 .
\]
Indeed the surviving earlier scalar inputs are offseed and come from an actual vector in \(G\), whose advance is in \(F_8\). The genuine scalar primitive discrepancy also lies in \(F_8\). Taking their difference shows the claimed restriction since on living seed rows \(G,\mathbf v\) vanish. The polynomial \(q_p\) is the same for all tested rows for that input \(p\): the full offseed scalar vector is fixed for the input, and strictness discards its future entries at any one row.

Put
\[
 H_4(X)=X\prod_{i=1}^3(X-a_i),\qquad
 H_5(X)=X\prod_{i=1}^4(X-a_i).
\]
Use \(H_4(X)(X-\chi)X^k\) for \(k=0,1,2\) at the first four opens; use \(H_5(X)(X-\chi)X^k\) for \(k=0,1\) at the first five. These inputs vanish at all earlier seed clocks in the corresponding tests, even if an earlier seed label has occurred more than once. The factor \(X\) covers the origin and its possible mate; the \(X-\chi\) factor covers the dead label. The exact two-moment guards in the replay give \(w_i\ne0\) for all five sites: at each of the first four at least one of its three scalar values is nonzero for every real \(\chi\), and at the fifth its two scalar values cannot both be zero for any real \(\chi\). The guard uses the nonzero determinant of a pair of successive moment slices, not a sign assumption about \(\chi\).

Let \(\lambda_i^{(4)}\) denote the barycentric coefficient on the four distinct clocks \(a_1,a_2,a_3,a_4\). For the set \(a_1,a_2,a_3,a_5\) write \(\lambda_i^{(5)}\). Set \(u_i=\lambda_i^{(4)}/w_i\) for \(i\le4\) and \(u_5=\lambda_5^{(5)}/w_5\). For \(i\le3\) the ratio \(s_i=\lambda_i^{(5)}/\lambda_i^{(4)}\) is \((a_i-a_4)/(a_i-a_5)\). Put
\[
 M_{ik}=I_{a_i}\!\left(H_4(X)(X-\chi)X^k\right),\qquad
 V_{ik}=I_{a_i}\!\left(H_5(X)(X-\chi)X^k\right).
\]
Each entry is affine in \(\chi\). Taking the highest Newton coefficient of the quadratic evaluation polynomial yields
\[
 \sum_{i=1}^4 M_{ik}u_i=0\ (k=0,1,2),\qquad
 \sum_{i=1}^3 s_i V_{ik} u_i +V_{5k}u_5=0\ (k=0,1).
\]
Eliminating \(u_5\) in the last two equations adds a row
\[
        (\,s_i(V_{51}V_{i0}-V_{50}V_{i1})\,)_{i=1}^3,\quad 0
\]
to the three \(M\)-rows. All four rows annihilate the nonzero vector \((u_1,u_2,u_3,u_4)\). Call their determinant \(D(\chi)\). Its degree is at most five, and the replay verifies nonzero coefficient of degree five for each of the 420 patterns (unordered first triple, then ordered fourth and fifth). In particular \(\chi\) must lie in a finite algebraic set. The replay also excludes every candidate value from a positive pair closing at exactly six already opened living labels, by the earlier single moment condition on that closure. This sharper positive-closure result is not needed for the final contradiction; the earlier six-label threshold already keeps positive closures out of the first five openings.

## 2. The dead pair cannot close before the sixth positive living opening

Suppose both of its original physical sites occur before the sixth positive living opening. Take
\[
                  H_6(X)=X\prod_{i=1}^5(X-a_i),
                  \qquad p(X)=H_6(X)(X-\chi).
\]
This input has degree seven and vanishes at all seed predecessors of both dead sites. Thus at each dead site its scalar primitive value is the same \(I_\chi(p)\); after removing offseed inputs as before, the actual pure correction belongs to \(F_8\). Pair it with the opposite signed \(\mathbf d\)-entries of that dead fibre. The scalar value and the constant dead indicator cancel, leaving the nonzero pool of \(\mathbf d\odot\mathbf w\) at \(\chi\) times \(q_p(\chi)\). Hence \(q_p(\chi)=0\).

On the first three positive living opens, the values of this quadratic \(q_p\) are \(I_{a_i}(p)/w_i\). Interpolating at \(\chi\) expresses its zero value as the row
\[
 \sum_{i=1}^3
     (a_i-a_4)I_{a_i}(p)\prod_{\substack{1\le j\le3\\j\ne i}}
                                      (\chi-a_j)\,u_i=0 .
\]
Here the factor \(a_i-a_4\) converts the three-point cardinal denominator to \(\lambda_i^{(4)}\). Adjoin a zero fourth entry, and take the determinant with the same first three \(M\)-rows. This polynomial of degree at most six and \(D\) would have the same finite root. The exact replay certifies their Sylvester matrices nonsingular in every one of the 420 patterns, so this is impossible. Therefore the first five positive living stages have no earlier dead mate. They also have no earlier positive living mate by the previously established live closure threshold. An earlier origin mate causes no difficulty in the next comparison.

## 3. The actual pure input \(C\mathbf w\) gives a second incompatible polynomial

At a root of \(D\), the three-by-four \(M\)-matrix has rank three: its signed minors \(U_i(\chi)\), \(i\le4\), are not all zero, by the exact cofactor resultant checks. Since the first four actual weights themselves are nonzero, the normalized cofactor ratios obey
\[
                        w_i=\lambda_i^{(4)}/U_i(\chi)
                                            \qquad(1\le i\le4),
\]
after rescaling the whole actual column by one nonzero scalar. All \(U_i(\chi)\) are thus nonzero at an actual solution. Put \(S=V_{50}^2+V_{51}^2\ne0\); the fifth normalized reciprocal and the other reciprocals in its Newton functional can be written
\[
 \begin{aligned}
     S u_5 &=-\sum_{i=1}^3 s_i U_i
                          (V_{50}V_{i0}+V_{51}V_{i1}),\\
     S\,\lambda_i^{(5)}/w_i&=S s_iU_i\qquad(i\le3).
 \end{aligned}
\]
These are actual stage ratios, not auxiliary scalar solutions.

Interpolate the actual pure input \(C\mathbf w\) by a scalar polynomial \(p_*\) of degree at most five on the six distinct nodes
\[
                           0,\ \chi,\ a_1,a_2,a_3,a_4.
\]
At \(0\) its prescribed value is zero, at \(\chi\) it is \(\chi\) times the actual \(\mathbf w\)-value at the first dead site, and at \(a_i\) it is \(a_i w_i\) at each first living site. This matches all seed inputs preceding each of the first five positive living openings: there is no earlier mate at a nonzero label, and any origin mate has \(C\mathbf w=0\) because its clock is zero. Even if the dead first site has not yet appeared at a particular early row, its assigned polynomial value does not affect that row. The mismatch on actual earlier offseed rows belongs to \(G\). Because \(A C\mathbf w\in F_8\), \(A G\subset F_8\), and the degree-five scalar primitive discrepancy is in \(F_6\), the five values \(I_{a_i}(p_*)/w_i\) must themselves lie in a quadratic evaluation space.

For explicit elimination write
\[
   J_i(X)=X\!\!\prod_{\substack{j\le4\\j\ne i}}(X-a_j),\qquad
   B_i=U_i(a_i-\chi).
\]
The degree-five interpolant is
\[
 p_*(X)=\kappa H_5(X)+
             \sum_{i=1}^4
                     \frac{(\lambda_i^{(4)})^2}{B_i}(X-\chi)J_i(X),
\]
with \(\kappa\) containing the unknown actual value at the dead site. All denominators are nonzero at an actual solution, since the dead clock is distinct from active clocks and all first-four cofactors are nonzero there. At the first four output clocks take the highest Newton coefficient; at the four-clock subset \(a_1,a_2,a_3,a_5\) take the analogous coefficient scaled by \(S\). These give two equations in \(\kappa\). In each equation multiplying the constant term (from the cardinal summands) by \(\prod_i B_i\) clears the same nonzero denominators. Eliminate \(\kappa\) from these two linear equations by taking their two-by-two determinant. This produces an explicit polynomial condition in \(\chi\), evaluated by the replay with the degree-five \(D\) as modulus. Reducing modulo \(D\) is legitimate because of its checked nonzero leading coefficient and the already necessary equation \(D(\chi)=0\). The exact Sylvester test shows the reduced last polynomial and \(D\) have no common finite root in all 420 cases. This is the contradiction, excluding the stated original chart.

## 4. Exact arithmetic and scope

Run the standalone replay.py with Python 3. It encloses each positive algebraic root of the rational derivative factor in disjoint rational brackets by exact bisection; evenness and the degree give all six noncentral roots. It uses outward-rounded dyadic integer intervals thereafter. The polynomial operations, primitive evaluations and Gaussian pivot tests each enclose their exact real algebraic result. Successful nonzero pivots prove a genuinely nonsingular Sylvester matrix. The polynomial remainder step drops only the leading coefficient known algebraically to cancel. No root or input is taken from a numerical candidate list. Signs of \(\chi\), distances to the living labels, and intervals of \(\chi\) itself are not assumed.

The checks cover 2,100 first-head guards, 420 opening patterns, 2,100 six-open positive-close candidates, 420 early dead-closure resultants, and 420 final resultants with the needed leading-coefficient and cofactor guards. The original dead-at-origin case at pooled rank eight, pooled rank nine, and other midpoint or seed counts remain outside this exclusion. This is written mathematics plus exact arithmetic, not an end-to-end Lean theorem.
