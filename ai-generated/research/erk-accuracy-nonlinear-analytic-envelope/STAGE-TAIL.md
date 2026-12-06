# Cancellation-aware finite-step B-series tail certificate

The crude unsigned tableau majorant can obscure all low-grade cancellations in stage amplitudes. A sharper rigorous remainder uses already computed signed tree coefficients before taking their absolute values.

For normalized derivative profile q (q_0=1,0≤q_k≤1), write \(w_t=\prod_{v\in t}q_{\deg^+(v)}\) and \(g_q(x)=\sum_{k\ge0}q_kx^k/k!\) (e^x for the unrestricted unit jet). Define at radius r>0 the two nonnegative scalar series for each explicit stage:
\[
S_i(r)=\sum_t\frac{r^{|t|}w_t}{\sigma(t)}
|(A\boldsymbol\Phi_t(A))_i|,\qquad
K_i(r)=\sum_t\frac{r^{|t|-1}w_t}{\sigma(t)}
|\Phi_t(A)_i|.
\tag{17}
\]
Both converge by the prior absolute majorant. The rooted-tree recurrence gives **exactly**
\[
K_i(r)=g_q(S_i(r)).
\tag{18}
\]
Indeed a root with k children contributes q_k, each child's weighted stage argument coefficient, and the product of child symmetry factors times child multiplicity factorials. The root contributes r^{|t|-1}, exactly the product of r^{|child|}. Taking absolute values of the product preserves equality, and summing the child multisets produces the Taylor coefficient 1/k! in g_q. This uses \(|(A\Phi_u)_i|\), not \((|A||\Phi_u|)_i\).

Let \(S_{i,\le N}\) and \(K_{i,\le N}\) denote the partial sums of (17) over \(|t|\le N\). Note the powers: S includes through r^N; K includes through r^{N−1}. For the omitted stage-state tree terms, the triangle inequality applied to the **linear combination only for trees larger than N** gives
\[
S_i\le S_{i,\le N}+r\sum_{j<i}|a_{ij}|
(K_j-K_{j,\le N}).
\]
Hence recursively choose
\[
\overline S_i=S_{i,\le N}+r\sum_{j<i}|a_{ij}|
(\overline K_j-K_{j,\le N}),\qquad
\overline K_i=g_q(\overline S_i).
\tag{19}
\]
Explicitness makes this well-defined by increasing stage index; all omitted masses are nonnegative and g_q is increasing on the nonnegative ray. Induction gives true S_i≤overline S_i, K_i≤overline K_i. The output absolute coefficient tail through omitted trees \(|t|>N\) satisfies
\[
\sum_{|t|>N}\frac{r^{|t|}w_t}{\sigma(t)}
|\mathbf b^T\!\boldsymbol\Phi_t(A)|
\le r\sum_i|b_i|(\overline K_i-K_{i,\le N}).
\tag{20}
\]
Add the true-flow omitted positive coefficient mass to bound the error envelope tail. This is an upper bound for every field, with no fitted safety factor; the stage sums are the exact free-tree absolute coefficient masses. In interval implementation replace S partial by upper endpoint, K partial by lower endpoint, absolute coefficients and g_q by outward uppers, preserving induction. Take the minimum with the original unsigned-tableau upper when both available. The same known stage tree coefficients through N determine all stage masses; no new tree grades or actual ODE solves.

The sharper bound preserves cancellations for every already enumerated tree, unlike replacing A by |A| before the rooted-tree recurrence. It may still be pessimistic for omitted terms, and it does not change the exact all-normed-space minimax or improve practical score ranking by itself. Pilot 6 methods ×45 archived cases: full unweighted finite upper coverage 223→270; factor-two brackets 120→236. Profile weighted factor-two 135→270, factor-1.1 135→258; median upper/lower61.34→1.000012, maximum improved1.806. Full forty-method test in progress. Code nonlinear-analytic-envelope-stage-tail.py includes original and improved certificates together so parent can publish one replay/data artifact, not duplicate raw results.
