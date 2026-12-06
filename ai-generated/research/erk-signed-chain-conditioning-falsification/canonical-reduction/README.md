# Canonical reduction does not rescue signed-chain conditioning

Status: independently peer-audited mathematical addendum to the signed-chain falsification theorem, with an independently replayed exact Laurent-polynomial certificate; not Lean formalization. It strengthens that theorem to the usual minimal full elementary-weight realization, not merely an unreduced tableau with duplicate stages.

**Theorem.** Whenever explicit order \(p\ge4\) is attainable with row cap \(k\ge1\), there is a family of exact-order-\(p\) canonically reduced ERK tableaux of one fixed finite stage count (for all sufficiently large \(M\)), still with row cap \(k\), for which every signed relative chain coefficient condition number through order \(p\) approaches its ideal value \(n\), while the actual signed relative coefficient condition number of the order-\(p\) bush tends to infinity at least as \(M^{p-3}\). In particular, exact duplicate-profile merging and dead-stage pruning cannot invalidate the earlier counterexample.

The explicit example below has just fifteen stages, one nonzero per row and exact order four, with positive internal entries and signed output weights. It is already a minimal realization of its own full elementary-weight series.

## 1. Stage-profile quotient and derivative monotonicity

Two stages are equivalent if their Butcher weight-vector entries agree for every rooted tree. The linear span of the weight vectors is an algebra under entrywise multiplication (rooted sum), contains the constant vector one and separates the equivalence classes. It therefore contains the indicator vector of every equivalence class: for each other class choose one distinguishing algebra element, normalize its difference to be one on the desired class and zero on the other, and take the product.

Extension maps this algebra into itself by \(A\). Thus for each pair of classes \(C,D\), the row sum
\[
                   \bar a_{CD}\coloneqq \sum_{j\in D}a_{ij},
                                      \qquad i\in C,
\tag{1}
\]
is independent of the representative \(i\): it is the \(i\)-th entry of \(A\) applied to the indicator of \(D\). Define \(\bar b_C=\sum_{i\in C}b_i\). Order the classes by their earliest original stage. For the earliest representative of \(C\), every nonzero original entry reaches an earlier class, so the quotient \(\bar A\) is strictly lower triangular and has no more than \(k\) entries in a row. The recursive weight-vector identities give the same full elementary weights in this quotient. Prune any class not reachable along nonzero predecessor edges from a class with nonzero output weight; this again preserves all weights and the row cap.

These are the standard canonical reduction operations. For completeness, the remaining distinct stage profiles span the entire coordinate space by the indicator argument above. The stump rows span its dual: for a live stage choose a nonzero path from an output stage to it and insert the corresponding stage indicators as diagonal multipliers between the successive applications of \(A\) and the output row. Each indicator is a linear combination of weight vectors, so these multipliers are linear combinations of rooted-sum stump operations. The resulting row is a nonzero scalar times precisely the target coordinate functional. The tree/stump pairing matrix consequently has rank equal to the remaining stage count; any tableau with the same full elementary weights factors that same matrix through its stage space. This proves minimality for the full series. It is not a claim of minimal stage count among methods satisfying only the order-\(p\) conditions.

For any tree \(t\) define its signed relative coefficient condition number with the usual factorial normalization:
\[
 \kappa_t\coloneqq
 t!\left(\sum_i|b_i\partial_{b_i}w_t|
                   +\sum_{i>j}|a_{ij}\partial_{a_{ij}}w_t|\right),
                 \qquad w_t=\mathbf b^\top\boldsymbol\Phi_t(A).
\tag{2}
\]
This is the supremum of the first-order absolute change of \(t!w_t\) under independently bounded relative coefficient directions. It cannot increase under the above quotient and pruning.

Indeed, any relative direction for \(\bar a_{CD}\) lifts to the original tableau by multiplying **every** entry \(a_{ij}\) from \(i\in C\) to \(j\in D\) by the same factor \(1+\epsilon u_{CD}\). Do the analogous common scaling of the output weights in each class. The relative multipliers remain bounded by one in absolute value. The aggregate row sums at the perturbed coefficients are exactly the perturbed quotient sums, including zero sums (where one may leave the entries unchanged). Thus the original partition remains equitable, meaning that all row sums to a given class agree within a class. Induction on rooted trees shows that its full perturbed elementary weights coincide with those of the perturbed quotient, for every \(\epsilon\). Differentiating, every permitted quotient derivative has been realized by a permitted original direction; the supremum in (2) cannot increase. The same argument for pruning extends a live relative direction by leaving dead entries unchanged, since all paths to a dead stage still involve a structural zero.

In particular, on exact order-\(p\) tableaux the chain condition numbers satisfy
\[
                       n\le\bar\kappa_n\le\kappa_n .
\tag{3}
\]
The first inequality is homogeneity. Hence the previously constructed raw families with \(\max_{n\le p}(\kappa_n-n)=O(M^{-1})\) retain that property after reduction.

## 2. Why the nonlinear explosion is not removed

In the earlier height/grade-isolation construction the positive base has clocks zero or one. Every stage in a correction block has clock of the form \(M\zeta_i\), with a fixed scalar \(\zeta_i\), and its output weight is either zero or a fixed coefficient times \(M^{-d}\), where \(d\) is the corrected grade, at least two.

The grade-two, height-one correction is nonzero on the three-vertex bush: its elementary weight corrects \(1/2\) to \(1/3\). Group its output stages by the fixed clock slope \(\zeta_i\). If all nonzero slopes had zero total output coefficient after removing the common factor \(M^{-2}\), that bush contribution would be zero. Thus there is a fixed slope \(\zeta\ne0\) for which the total grade-two output coefficient \(W\ne0\). For all sufficiently large \(M\), the total output weight in the *entire* tableau at clock \(M\zeta\) is
\[
                            M^{-2}W+O(M^{-3}).
\tag{4}
\]
The other correction grades are at least three and the bounded base clocks cannot equal this diverging clock.

Profile-equivalence classes refine the clock grouping, since the weight of the two-vertex chain is the clock vector. Summing output weights in classes and pruning zero-output dead stages do not change the total in (4). In the reduced tableau, for the order-\(p\) bush, the sum of the absolute relative derivatives in its output coefficients over these clock classes is therefore at least
\[
           |M\zeta|^{p-1}\left|M^{-2}W+O(M^{-3})\right|
                              =\Omega(M^{p-3}).
\tag{5}
\]
This uses only the triangle inequality, not the survival of a particular unmerged stage. The bush normalization \(t!=p\) preserves this growth. The remaining derivative contributions can only increase the condition number. The absolute monomial factors likewise diverge since the absolute row sum dominates the magnitude of the row sum.

Finally the reduced pattern is eventually constant. Each of the finitely many original stage profile coordinates is a polynomial in \(M\). For each pair of stages either every such polynomial agrees identically, or at least one difference is a nonzero polynomial and has finitely many exceptional roots. Taking the finite union over pairs, the stage equivalence partition is fixed beyond a finite threshold. Quotient row entries are polynomials and output weights finite Laurent polynomials in \(M\); their zero patterns similarly stabilize, except for identically zero entries. Thus pruning and the fixed finite reduced stage count eventually stabilize. This proves the theorem, preserving row cap, exact order, near-ideal chain sensitivity and the nonlinear divergence.

## 3. A direct fifteen-stage row-one example

The following explicit tableau can be obtained by reducing the previous 226-stage order-four example. It is also verified directly, without relying on that original construction. Indices are zero-based; each row has just the indicated predecessor coefficient, and every other entry is zero. Let \(M>3\).

\[
\begin{array}{c|c|c|l}
i&\text{predecessor }j&a_{ij}&b_i\\\hline
0&-&0&1/2+1/(3M^2)-1/(18M^3)\\
1&0&1&1/3\\
2&1&1&1/8\\
3&2&1&1/24\\
4&0&M/2&-5/(3M^2)+5/(6M^3)\\
5&0&M&13/(6M^2)-2/(3M^3)\\
6&0&2M&-2/(3M^2)+17/(96M^3)\\
7&0&3M/2&-1/(3M^2)+1/(9M^3)\\
8&0&3M&1/(6M^2)-1/(18M^3)\\
9&0&M/3&0\\
10&9&M/2&-1/(2M^3)\\
11&5&M&1/(6M^3)\\
12&0&4M/3&0\\
13&12&2M&1/(32M^3)\\
14&6&2M&-1/(24M^3)
\end{array}
\tag{6}
\]

Every coefficient is nonnegative in \(A\), but not in \(\mathbf b\). All stage profiles are distinct for \(M>3\): their one-predecessor signatures are distinct, and the constant coefficient one can only coincide with a distinct scaled coefficient for \(M\le3\). Induction in stage order proves distinctness of the full profiles: different nonzero row sums distinguish clocks; if those sums coincide but the predecessor profiles differ, extending a distinguishing tree gives different entries. All stages with zero output weight (9 and 12) are predecessors of nonzero-output stages, and every displayed nonzero output polynomial remains nonzero for \(M>3\). Thus no dead or equivalent stages remain. This verifies the minimal full-series realization by §1.

The companion exact script computes the eight order-at-most-four elementary weights as Laurent polynomials and checks that they are exactly the required constants. The next chain weight is zero, so the order is exactly four. The signed relative chain derivatives give identically for \(M>3\)
\[
 \begin{aligned}
 \kappa_1-1&=\frac{16}{3M^2}-\frac{167}{144M^3},\\
 \kappa_2-2&=\frac{64}{3M}-\frac{29}{6M^2},\\
 \kappa_3-3&=\frac9M,\\
 \kappa_4-4&=0 .
 \end{aligned}
\tag{7}
\]
The largest excess is the second. In contrast the actual signed relative condition number of the four-vertex bush is
\[
                           \frac{640M}{3}-44 .
\tag{8}
\]
Because each row has one entry at most, this last quantity is \(16\sum_i |b_i c_i^3|\), not merely a monomial estimate of a signed derivative.

The exact replay checks the signs of every derivative Laurent polynomial for all \(M>3\), not only at sampled values. For a nonzero Laurent polynomial, its leading term determines the sign once \(M>1\) exceeds the sum of magnitudes of its lower coefficients divided by the magnitude of its leading coefficient. All thresholds here are at most three. Thus (7)–(8) are exact on the entire specified parameter range. For example, at \(M=2^{20}\) the second chain excess is \(44739233/2199023255552\) (about \(2.03\cdot10^{-5}\)), while the bush condition number is \(671088508/3\) (about \(2.24\cdot10^8\)).

This is an explicit falsification of chain-only coefficient sensitivity even after standard canonical reduction. It is not a new efficient RK design, and does not assert a similar counterexample with only the minimum number of stages required for order four.
