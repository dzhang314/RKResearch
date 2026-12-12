# Physical look-ahead in the one-exterior all-live prefix

Consider the normalized real width-twenty DIRK14 seven-pair chart of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and one ordinarily weighted exterior singleton. Assume the pure mask \(U=F_6^0\) is noninvariant and the first three proper retained debuts are live, at distinct nonzero clocks \(a,b,c\) in physical order.

The first proper debut has at least three earlier exterior ghosts, and the second has at least four. If a ghost is physically later than the third proper debut, it is unique. In that case two degree-bounded primitive vectors and two actual ghost mask moments determine the direction of the first three heads, as in (4). None of these general assertions requires the first ordinary proper weight to be the fourth debut, or a dead terminal row. A later exterior ghost may have a numerical clock coinciding with any of \(a,b,c\); no assertion here rules out such a coincidence.

## 1. Later ghost coefficients and actual tap polynomials

By the [physical flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md), the full mask consists of the five physical exterior ghost axes. On them \(U=\ker\alpha\) for a nonzero row \(\alpha\). Noninvariance gives the exact physical kernels
\begin{equation}
       F_3=\ker(\alpha,\alpha C,\alpha C^2,\alpha C^3),\quad
       F_4=\ker(\alpha,\alpha C,\alpha C^2),\quad
       F_5=\ker(\alpha,\alpha C).
\tag{1}
\end{equation}
There are at least four distinct \(\alpha\)-supported ghost clocks. The true cubic defect \(\mathbf g=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) generates \(F_3\) and is nonzero at the earliest nonzero clock: the genuine \(C(2)\) equation gives \(\delta_i=c_i/2\) there, so \(g_i=c_i^3/6\), as in the [actual cubic kernel argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-prefix/README.md#2-a-weighted-debut-pays-a-true-order-seven-prefix-and-an-exact-ghost-tap). That earliest nonzero clock is no later than the first proper retained debut.

A ghost physically later than that first proper debut cannot be \(\alpha\)-inactive: four distinct support clocks on the other four axes would make the one-dimensional \(F_3\) exactly the inactive later axis. Two such later ghosts cannot have the same numerical clock either. They would both be active, and with at least four support clocks the one-dimensional \(F_3\) would be contained in their repeated fiber, by the rank-four Vandermonde equations in (1). Either alternative contradicts the earlier nonzero \(g_i\). This argument concerns only two physical ghost axes, not any coincidence of a ghost clock with an ordinary class.

At each of the three live raws \(s=a,b,c\), the actual tap at ghost \(i\) is \(\alpha_i Q_s(c_i)\) for a polynomial \(Q_s\) of degree at most two: the live raw kills \(AF_4\subset F_5\), so its row lies in the annihilator of that ghost kernel. The polynomial is unique because of the four distinct support clocks. Consequently each later ghost forces a root of \(Q_s\) by actual lower triangularity and the active coefficient just proved.

## 2. The first two physical prefix counts

There is no pair completion strictly before the fourth proper retained debut, by the [original one-cut prefix test](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-exterior-ghost-tail/README.md#3-all-exterior-ghosts-are-early-in-the-specified-all-live-cases). In particular, the only non-ghost clocks on the first proper row's literal prefix are \(0,a\). Its \(C(5)\) equation on \(x(x-a)\) therefore proves that \(Q_a\ne0\), since the primitive at \(a\) is \(-a^3/6\ne0\). Three later ghosts would give three distinct roots of \(Q_a\), impossible. Thus at least three of the five ghosts precede the first proper raw.

Now apply the first two \(C(5)\) rows to \(G_2,xG_2\), \(G_2=x(x-a)(x-b)\). These inputs are zero at the non-ghost clocks of both literal prefixes. The two-by-two primitive matrix at \(a,b\) is invertible: a kernel polynomial in \(G_2\mathcal P_1\) would have a primitive of degree at most five with three double roots at \(0,a,b\). Thus \(Q_a,Q_b\) are independent, because otherwise the corresponding ghost evaluations would have rank at most one. If two ghosts were physically later than the second proper raw, both tap polynomials would have the same two distinct roots, which is impossible. Hence at least four ghosts precede the second proper raw. In particular its physical index is at least \(7\), and at most \(8\), since all ghost and class counts before it are literal and no pair has completed.

## 3. One late ghost determines the head direction by two mask moments

Let \(\mathbf h_3\) be the restriction of the true sixth head to the three actual non-ghost raws \(a,b,c\). A combination of their three tap rows whose coefficient vector is orthogonal to \(\mathbf h_3\) has ghost polynomial of degree at most one. To see this, take a genuine vector of \(F_5\) with \(\alpha C^2\) nonzero, which exists by the four distinct support clocks. Its advance by \(A\) lies in \(F_6\), so the three proper evaluations of this advance, proportional to the three leading quadratic coefficients of \(Q_a,Q_b,Q_c\), lie in the head line. This argument also covers all three quadratic coefficients being zero.

If a ghost is physically after the third proper raw, the preceding count permits at most one; let its clock be \(d\). Every \(Q_s\) shares the factor \(x-d\). Thus for every \(\boldsymbol\xi\perp\mathbf h_3\), the combined ghost polynomial is a scalar multiple \(\mu_{\boldsymbol\xi}(x-d)\). Define
\begin{equation}
 \begin{split}
       G_3(x)&\coloneqq x(x-a)(x-b)(x-c),\\
       \mathbf V_i&\coloneqq
           \left(\int_0^s x^iG_3(x)\,dx\right)_{s=a,b,c},\\
       L_i&\coloneqq
           \sum_{j\ {\rm ghost}}\alpha_j(c_j-d)c_j^i G_3(c_j),
                    \qquad i=0,1.
 \end{split}
\tag{2}
\end{equation}
The two inputs have degrees four and five. Their scalar primitive discrepancies lie in \(F_6\). Evaluating a head-orthogonal combination kills those discrepancies, and the true non-ghost inputs vanish on each literal prefix. Consequently
\begin{equation}
                        \boldsymbol\xi^{\mathsf T}\mathbf V_i
                                 =\mu_{\boldsymbol\xi} L_i,\qquad i=0,1.
\tag{3}
\end{equation}
The primitive columns \(\mathbf V_0,\mathbf V_1\) are independent: a kernel on their span would make the primitive of a nonzero input in \(G_3\mathcal P_1\) have degree at most six and four double roots at \(0,a,b,c\). If \(L_0=L_1=0\), equation (3) would therefore put both independent primitive columns in the single head line, a contradiction. Hence
\begin{equation}
                \mathbf h_3\ \text{spans the same line as}\
                         L_0\mathbf V_1-L_1\mathbf V_0 ,
\tag{4}
\end{equation}
which is nonzero. Neither (3) nor (4) divides by either individual moment. All statements remain valid when \(d\) coincides with a proper clock.

## 4. Optional specialization at a first weighted fourth debut

If the first physically weighted nonorigin raw is also the fourth proper debut, use the [literal stage-ten prefix](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-normal/README.md) and divide by its original clock. In these units \(a,b,c,d\) and the three columns in (2) are the normalized values, \(\delta\) is the actual terminal diagonal, and the normalized ghost output is \(\kappa\alpha\). Then the two exact output moments on \(x^i(x-d)G_3\) are
\begin{equation}
          \kappa L_i=\int_0^1 x^i(x-d)G_3(x)\,dx
                              -\delta(1-d)G_3(1),\qquad i=0,1.
\tag{5}
\end{equation}
Indeed inputs at the old non-ghost clocks vanish, and the only other physical output is the normalized terminal row at \(1\), whose weight is \(\delta\). Neither identity drops this diagonal term. The [separate nonzero-moment theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-moments/README.md) pays \(\kappa\ne0\) in this particular placement; equivalently (5) can be read conditionally whenever that guard is available. Thus in this branch the head direction in (4) involves only the proper clocks, \(d\), and \(\delta\), rather than two independent head ratios. This is not a determination of \(d\) or \(\delta\), nor an exclusion of the branch.

## Replay

Source-only proof; verification checks the exact parent manifests without invoking arithmetic sweeps or Lean.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
