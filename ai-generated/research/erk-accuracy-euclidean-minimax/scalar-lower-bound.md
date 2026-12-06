# A scalar lower bound and diagonal constraints for Euclidean minimax

The dimension reduction proposed in the latest review is already proved in [highest-tensor-elimination.md](highest-tensor-elimination.md): compress to the elementary differentials of proper subtrees in the support and the unit direction of the principal error. This yields the same bound \(1+\sum_{j<n}T_j\) (or the support-specific bound), attainment, and algebraic decidability already established in the main document. The higher-derivative elimination there also applies. Two additional exact observations are useful.

## Diagonal derivative constraints suffice

For a symmetric \(k\)-linear map \(T:H^k\to H\) on a finite-dimensional real Hilbert space, its usual induced operator norm satisfies

\[
\|T\|_{\mathrm{op}}
=\sup_{\|\mathbf x\|\le1}\|T(\mathbf x,\ldots,\mathbf x)\|. \tag{1}
\]

To see this, for each unit output vector \(\mathbf z\), apply Banach's theorem for symmetric scalar multilinear forms to
\(\langle \mathbf z,T(\cdot,\ldots,\cdot)\rangle\). Taking the supremum over \(\mathbf z\) proves (1), because the suprema over independent domains commute. The scalar theorem is stated as equation (2) of Carando and Rodríguez, [*Symmetric multilinear forms on Hilbert spaces: where do they attain their norm?*](https://arxiv.org/abs/1810.09373), with reference to Banach's 1938 paper.

Consequently the quantified polynomial constraints in the exact finite-dimensional Euclidean optimization require only a single input vector per derivative:

\[
  \forall \mathbf x\quad
   \|\mathbf x\|^2\le1\ \Longrightarrow\
   \|T(\mathbf x,\ldots,\mathbf x)\|^2\le1. \tag{2}
\]

This is an exact reduction, not a sampling relaxation. It may reduce the cost of real-algebraic or sum-of-squares certificate searches, but does not itself make high-order exact optimization practical.

## Sharp scalar autonomous lower bound

At a point of a scalar autonomous vector field, let \(a_k=f^{(k)}(0)\). Let \(m_k(t)\) be the number of vertices of outdegree \(k\) in \(t\). The elementary differential is

\[
 F_t(0)=\prod_{k=0}^{n-1} a_k^{m_k(t)},\qquad |t|=n, \tag{3}
\]

directly by the rooted-tree recursion. Under the same unit derivative bounds as in the Euclidean norm, the sharp one-dimensional quantity is therefore

\[
 \mathcal E_n^{\rm sc}(\mathbf e)
 \coloneqq
 \max_{-1\le a_0,\ldots,a_{n-1}\le1}
 \left|\sum_{|t|=n}e_t\prod_{k=0}^{n-1}a_k^{m_k(t)}\right|.
 \tag{4}
\]

We have \(\mathcal E_n^{\rm sc}\le\mathcal E_n\le\|\mathbf e\|_1\). Any admissible scalar derivative values are realized by their finite Taylor polynomial. The unit-value reduction in highest-tensor-elimination.md allows \(a_0=1\) here: once \(|a_0|=1\), the sign of \(f(0)\) can be changed by reflecting the scalar coordinate. Thus there is no arbitrary choice of scalar test problem.

After setting \(a_0=1\), the exponents satisfy
\[
 \sum_{k=1}^{n-1} k\,m_k(t)=n-1.
\]
They are indexed by the integer partitions of \(n-1\). Each such partition occurs: start with one leaf and, for each positive part \(k\), replace any leaf by a vertex with \(k\) leaf children. The tree has precisely the desired nonleaf outdegrees and the remaining vertices are leaves. In particular the scalar autonomous principal error depends only on sums of signed coefficients within outdegree-profile classes. Distinct monomials are linearly independent on the interior of the cube. The kernel of (4), as a seminorm on the rooted-tree coefficient space, therefore has dimension equal to the number of grade-\(n\) rooted trees minus the number of integer partitions of \(n-1\). No arbitrary normalization of relative versus conventional coefficients is introduced here; the \(e_t\) remain the conventional coefficients of (1) in the main document.

There is another simple reduction in the scalar optimization: if \(k>(n-1)/2\), the variable \(a_k\) occurs at most linearly, and no monomial contains two such high-order variables. The polynomial in (4) is of the form \(P+\sum_k a_k Q_k\), with \(P,Q_k\) depending only on lower derivatives. Maximization over those high derivatives gives exactly \(|P|+\sum_k|Q_k|\). In general it is incorrect to restrict *all* derivative variables to \(\{-1,1\}\); for example \(a_1^4-a_2^2\) (grade five) vanishes at every cube vertex but has maximum absolute value one on the cube.

Compare the four supported trees in equation (4) of the main document, with coefficients \((\alpha,\beta,\gamma,\delta)\). Put \(x=a_1^2\in[0,1]\), \(y=a_2\in[-1,1]\). Their scalar principal polynomial is

\[
   \alpha x^2+(\beta+\gamma)xy+\delta y^2. \tag{5}
\]

For the two signed profiles already realized by exact RK tableaux, the three sharp measures are

| Profile | Scalar autonomous | Euclidean | Arbitrary normed space |
|---|---:|---:|---:|
| \((1,1,1,1)\) | \(4\) | \(4\) | \(4\) |
| \((1,1,1,-1)\) | \(2\) | \(2\sqrt2\) | \(4\) |

Indeed \(x^2+2xy-y^2=2x^2-(y-x)^2\le2\), and it is bounded below by \(x^2-2x-1\ge-2\) on the stated rectangle; both signs attain magnitude two. More starkly \((0,1,-1,0)\) has scalar autonomous quantity zero by exact cancellation in (5), but Euclidean and arbitrary-norm quantities both equal two, by the proven four-tree formula. That signed coefficient profile can also be realized on an explicit RK matrix by the main document's elementary-weight surjectivity lemma.

Butcher and Podhaisky, [*Isomeric trees and the order of Runge–Kutta methods*](https://doi.org/10.1016/j.cam.2022.114480), [preprint](https://arxiv.org/abs/2112.01608), establish the different but related order-condition grouping for **scalar nonautonomous** problems through order twenty. Equation (3) is the simpler autonomous specialization; the nonautonomous grouping is finer. In particular scalar autonomous coverage cannot substitute for vector-field coverage, even at some lower grades.

These exact lower and upper benchmarks do not provide a predictive empirical ranking on general systems. They remain diagnostics of the signed principal coefficients.
