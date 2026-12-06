# The missing nonlinear row sensitivity at order four

Status: mathematical proof and exact relative-derivative replay, independently peer audited. This is an addendum to the bounded-abscissa chain-conditioning counterexample. It identifies exactly which additional quantity is needed to control the boundedness of all coefficient sensitivities through order four, under bounds on the abscissae and the actual signed chain sensitivities. It is a conditioning result, not an empirical accuracy ranking.

## 1. A row-sum component of the actual derivative

For an explicit RK tableau, put
\[
 L_i\coloneqq\sum_{j<i}|a_{ij}|,\qquad
 Q\coloneqq\sum_i |b_i|L_i .
\tag{1}
\]
Fix \(B\ge\max_i|c_i|\). For a tree \(t\), write \(w_t=\mathbf b^\top\Phi_t(A)\) and
\[
 \kappa_t\coloneqq
 t!\left(\sum_i|b_i\partial_{b_i}w_t|
             +\sum_{i>j}|a_{ij}\partial_{a_{ij}}w_t|\right).
\tag{2}
\]
The derivative in (2) is taken on the signed polynomial in the tableau coefficients before taking absolute values. Write \(\kappa_n\) for the \(n\)-vertex chain's condition number. In particular
\[
    \kappa_1=\sum_i|b_i|,\qquad
    \kappa_2=2\left(\sum_i|b_i c_i|+Q\right).
\tag{3}
\]

Consider the tree with \(a\) leaf children and one bush child having \(r\) leaves, where \(a,r\ge1\). Its elementary weight and density are
\[
     w_t=\mathbf b^\top C^a A\mathbf c^{\odot r},
       \qquad t!=(a+r+2)(r+1).
\tag{4}
\]
To understand its coefficient derivative, first regard \(\mathbf c\) and \(A\) as independent in (4). The derivative with respect to \(c_i\) is
\[
 h_i\coloneqq
    a b_i c_i^{a-1}(A\mathbf c^{\odot r})_i
        + r c_i^{r-1}(\mathbf b^\top C^a A)_i .
\tag{5}
\]
Then substitute \(\mathbf c=A\mathbf1\). The whole relative \(a_{ij}\) derivative is
\[
     a_{ij}\partial_{a_{ij}}w_t
                    =a_{ij}(h_i+b_i c_i^a c_j^r).
\tag{6}
\]
The first term is mediated by the change of row sum \(c_i\), and the second is the direct occurrence of \(a_{ij}\) in (4).

The natural condition number of the first component is
\[
                  S_{a,r}\coloneqq\sum_i L_i|h_i|.
\tag{7}
\]
Indeed, coefficient perturbations bounded by \(|\delta a_{ij}|\le |a_{ij}|\) induce independent row-sum perturbations ranging over \([-L_i,L_i]\). The maximum of the corresponding absolute first derivative \(|\sum_i h_i\delta c_i|\) is exactly (7), with no optimization over a test equation. This is one specific component of the actual condition number, not the whole derivative.

The remaining pieces of (2) are controlled by \(\kappa_2\). The absolute output-derivative sum is at most \(B^{a+r}Q\), since
\(|(A\mathbf c^{\odot r})_i|\le B^rL_i\).
The absolute sum of the direct stage derivatives in (6) is at most \(B^{a+r}Q\) as well. The triangle inequality and its reverse give
\[
             \left|\frac{\kappa_t}{t!}-S_{a,r}\right|
                  \le 2B^{a+r}Q
                  \le B^{a+r}\kappa_2 .
\tag{8}
\]
This relation holds without any order assumptions.

There is also an immediate lower bound for (7) on paid trees. Euler homogeneity in the independent abscissae gives
\(\sum_i h_i c_i=(a+r)w_t\).
Since \(L_i\ge|c_i|\), an exact condition \(t!w_t=1\) implies
\[
                            t! S_{a,r}\ge a+r .
\tag{9}
\]
Equality holds when all tableau coefficients and output weights are nonnegative: the expressions in (5) are then nonnegative and \(L_i=c_i\).

## 2. Boundedness equivalence through order four

Specializing (7) to \(a=r=1\) gives the single quantity
\[
       S_{1,1}=\sum_i L_i
                   \left|b_i(A\mathbf c)_i+
                             (\mathbf b^\top C A)_i\right|.
\tag{10}
\]
The corresponding tree is the fourth-order mixed branch, with elementary weight \(\mathbf b^\top C A\mathbf c\) and density \(8\). By (8),
\[
                \left|\frac{\kappa_t}{8}-S_{1,1}\right|
                                      \le B^2\kappa_2 .
\tag{11}
\]

**Theorem.** For any family of explicit RK tableaux, with uniformly bounded abscissae and uniformly bounded actual signed chain condition numbers through order four, the condition numbers of all trees through order four are uniformly bounded if and only if \(S_{1,1}\) is uniformly bounded. No bound on the absolute chain monomial factors is needed.

It remains only to check the three other nonchain trees through order four, because (11) handles the mixed branch. For the pure bush with \(j=2\) or \(3\) leaves, direct differentiation gives
\[
                  \frac{\kappa_t}{j+1}
                       \le B^j\kappa_1+jB^{j-1}Q .
\tag{12}
\]
The last nonchain tree is the extension of the three-vertex bush, of weight \(\mathbf b^\top\! A\mathbf c^{\odot2}\) and density \(12\). Its derivative involves the row sum of \(\mathbf b^\top\! A\). To bound it, use the three-vertex chain: its relative \(a_{ij}\) derivative is
\(a_{ij}(b_i c_j+(\mathbf b^\top\! A)_i)\).
Thus
\[
       \sum_i L_i|(\mathbf b^\top\! A)_i|
                   \le\frac{\kappa_3}{6}+B Q .
\tag{13}
\]
Differentiating the extended bush directly gives output and direct stage contributions each bounded by \(B^2Q\), and the row-sum-mediated contribution is bounded by twice \(B\) times the left side of (13). Therefore
\[
               \frac{\kappa_t}{12}
                   \le4B^2 Q+\frac{B\kappa_3}{3}
                   \le2B^2\kappa_2+\frac{B\kappa_3}{3}.
\tag{14}
\]
Equations (12) and (14) prove boundedness of these three trees under the chain bounds alone. The remaining equivalence is exactly (11). This proves the theorem, even for families with an unbounded number of stages.

For paid fourth-order conditions, (9) gives \(S_{1,1}\ge1/4\), which provides a natural baseline. It is the only possible unbounded nonlinear derivative direction at these grades under bounded abscissae and bounded signed chain norms. This is a boundedness theorem, not an assertion that all methods with similar \(S_{1,1}\) have similar realized nonlinear errors.

For example, the earlier exact five-stage family with abscissae \((0,1/2,1/2,1,1/2)\) has chain condition numbers approaching their lower bounds. Its last row has \(L_5=4m^2-1/2\), \((A\mathbf c)_5=m^2\) and \(b_5=m^{-3}\), with no successors. This row alone contributes \(4m-1/(2m)\) to (10), while all the other rows give bounded contributions. Equations (10)–(11) show the sharper leading asymptotics
\[
           \frac{S_{1,1}}m\longrightarrow4,\qquad
                  \frac{\kappa_t}m\longrightarrow32 .
\tag{15}
\]
The exact replay confirms these limits as rational-function leading coefficients. For comparison, classical RK4 has \(S_{1,1}=1/4\), \(\kappa_t=4\); the \(3/8\) rule has \(S_{1,1}=1/2\), \(\kappa_t=20/3\). These are exact conditioning quantities only.

## 3. Canonical stage reduction does not increase these row sensitivities

The quantities (7) also respect the canonical reduction by identical Butcher weight-vector profiles. Let the classes of identical profiles be denoted by \(G,H\). As usual, the quotient row coefficients and output weights are
\[
        \overline a_{GH}=\sum_{j\in H}a_{ij}\quad(i\in G),
                  \qquad \overline b_G=\sum_{i\in G}b_i.
\]
The first sum is independent of the chosen \(i\in G\), since the weight-vector algebra contains the class indicators and is closed under \(A\).

Both \(c_i\) and \((A\mathbf c^{\odot r})_i\) are constant on each class. Moreover
\[
 (\overline{\mathbf b}^{\top}\overline C^{\,a}\overline A)_G
                         =\sum_{i\in G}(\mathbf b^\top C^a A)_i.
\]
It follows that \(\overline h_G=\sum_{i\in G}h_i\), while
\[
                   \overline L_G
                          =\sum_H|\overline a_{GH}|
                          \le L_i\qquad(i\in G).
\]
Hence \(\overline L_G|\overline h_G|\le\sum_{i\in G}L_i|h_i|\), proving
\[
                         \overline S_{a,r}\le S_{a,r}.
\tag{16}
\]
Pruning stages with no active path to a nonzero output weight leaves (7) unchanged: the pruned weights and their backward contribution in (5) are zero, and no retained row has a nonzero edge to a pruned predecessor. Thus the row-sum component has the same monotonicity under canonical reduction as the full relative derivative condition number.

The companion exact replay includes 35 rational tableaux, 4,620 independently evaluated relative dual-number derivatives for the weights (4), all inequalities (8),(12)–(14), 840 comparisons under cloning and dead-stage extension, and the two leading coefficients in (15). This is entirely algebraic; there is no fitted score.
