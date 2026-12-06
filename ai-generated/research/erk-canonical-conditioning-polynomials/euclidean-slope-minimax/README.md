# Euclidean minimax amplification of independent stage-slope perturbations

The [preceding \(\ell^1\) theorem](../sharp-slope-minimax/README.md) identifies the absolute output-path polynomial as an attained worst-case amplification in that norm. Changing the state norm changes this minimax problem. In Euclidean space the exact answer is a semidefinite program, and it can be strictly smaller. There is also a limitation relevant to accuracy measures: for many tableaux its small-step value is determined by the stability polynomial alone, even if the tableau has large signed cancellations.

Fix a real \(s\)-stage explicit Runge–Kutta tableau \((A,\mathbf b)\), step size \(h>0\), and Lipschitz bound \(L\ge0\). Let \(E_{2,\epsilon}(A,\mathbf b;h,L)\) denote the supremum of
\(\|\mathbf y_1^{\rm pert}-\mathbf y_1^{\rm exact}\|_2/(h\epsilon)\)
over smooth globally \(L\)-Lipschitz autonomous fields on finite-dimensional Euclidean spaces, a common initial value, and independently perturbed stage slopes of error norm at most \(\epsilon>0\). All other arithmetic is exact. Put \(x=hL\), and let \(\mathbf a_i^T\) be the \(i\)th row of \(A\). Define
\[
\begin{split}
 W_2(x)^2\coloneqq\max_{G,\boldsymbol\rho}\;&\mathbf b^T G\mathbf b,\\
 &G\succeq0,\quad \rho_i\ge0,\quad
 \begin{pmatrix}\mathbf a_i^T G\mathbf a_i&\rho_i\\\rho_i&1\end{pmatrix}\succeq0,\\
 &G_{ii}\le1+2x\rho_i+x^2\mathbf a_i^T G\mathbf a_i
 \qquad (1\le i\le s).
\end{split}
\tag{1}
\]
All matrices and vectors here are real. This is a finite semidefinite program with one \(s\)-by-\(s\) matrix and \(s\) two-by-two matrix inequalities.

## 1. Exact minimax theorem

**Theorem.** For every real ERK tableau and every \(\epsilon>0\),
\[
 E_{2,\epsilon}(A,\mathbf b;h,L)\le W_2(hL).
\tag{2}
\]
If the full Butcher weight-vector profiles of its stages are distinct, equality holds. In particular, equality holds for the canonical minimal tableau of a full ERK series. Both the actual minimax and the semidefinite upper bound are minimized, over all ERK realizations of that series, by the canonical minimal tableau, for every \(h,L,\epsilon\) as above.

**Proof.** Let \(\mathbf e_i\) be the difference of the perturbed and exact \(i\)th stage slopes, divided by \(\epsilon\). Lipschitzness implies
\[
 \|\mathbf e_i\|_2\le1+x\left\|\sum_{j<i}a_{ij}\mathbf e_j\right\|_2.
\tag{3}
\]
The normalized output error is \(\|\sum_i b_i\mathbf e_i\|_2\). If \(G\) is the Gram matrix of these vectors, the constraints (3) are exactly the conditions in (1) after introducing \(\rho_i=\sqrt{\mathbf a_i^T G\mathbf a_i}\). Conversely any feasible \(G,\boldsymbol\rho\) in (1) obeys (3) under a Euclidean realization of \(G\), because \(0\le\rho_i\le\sqrt{\mathbf a_i^T G\mathbf a_i}\). Such a realization needs at most \(s\) coordinates. The feasible set is compact: the triangular inequalities (3) bound every \(\|\mathbf e_i\|_2\), hence every Gram entry, and the two-by-two constraints bound \(\rho_i\). Thus (1) is a maximum, and (2) follows.

To prove the converse for distinct stage profiles, it suffices to show that any feasible family \(\mathbf e_i\) can be approached by genuine perturbed runs. When \(L=0\), the constant zero field and slope perturbations all parallel with signs \({\rm sgn}(b_i)\) attain \(\sum_i |b_i|\), which is the maximum in (1).

Assume \(L>0\). Split
\(\mathbf e_i=\boldsymbol\eta_i+\boldsymbol\zeta_i\)
along the direction of \(\mathbf e_i\), using \(\|\boldsymbol\eta_i\|_2=\min(1,\|\mathbf e_i\|_2)\) and \(\|\boldsymbol\zeta_i\|_2=\max(0,\|\mathbf e_i\|_2-1)\); take both zero when \(\mathbf e_i=0\). By (3) a linear map \(S_i\) of Euclidean operator norm at most one exists with
\[
 \boldsymbol\zeta_i=xS_i\sum_{j<i}a_{ij}\mathbf e_j.
\tag{4}
\]
Indeed, if \(\mathbf u_i=\sum_{j<i}a_{ij}\mathbf e_j\ne0\), use the rank-one map taking \(\mathbf z\) to
\(\langle\mathbf z,\mathbf u_i\rangle\boldsymbol\zeta_i/(x\|\mathbf u_i\|_2^2)\); otherwise (3) gives \(\boldsymbol\zeta_i=0\), and the zero map suffices.

Use the baseline field and distinct stage arguments \(\mathbf x_i\) constructed in the \(\ell^1\) proof, now reducing its scale so that its Euclidean Lipschitz bound is \(L/2\). The argument-separation formulas do not depend on the norm. Choose the same disjoint smooth cutoffs \(\varphi_i\). For \(0<\theta<1/2\) put
\[
 B_\theta(\mathbf x)\coloneqq(1-\theta)L\sum_i\varphi_i(\mathbf x)S_i.
\tag{5}
\]
Its Euclidean operator norm is at most \((1-\theta)L\), and its derivative has a finite uniform bound \(C_\theta\). Choose coordinatewise smooth saturation \(\boldsymbol\chi\) equal to the identity near zero, with Euclidean derivative norm at most one and image of norm at most \(\rho\), where \(C_\theta\rho\le\theta L\). Use the globally smooth field
\[
 f_\theta(\mathbf x,\mathbf z)\coloneqq
 (\mathbf g_0(\mathbf x),B_\theta(\mathbf x)\boldsymbol\chi(\mathbf z)).
\tag{6}
\]
Its derivative has a block diagonal part of norm at most \((1-\theta)L\) and an off-diagonal part of norm at most \(C_\theta\rho\), hence norm at most \(L\). This gives global Euclidean Lipschitzness.

Starting at zero, add slope errors \((0,\epsilon\boldsymbol\eta_i)\). For sufficiently small \(\epsilon\), the saturation is the identity at every perturbed stage argument. In fact the candidate \(\mathbf z\) slopes are \(\epsilon\mathbf e_i(\theta)\), with
\[
 \mathbf e_i(\theta)=\boldsymbol\eta_i+
 (1-\theta)xS_i\sum_{j<i}a_{ij}\mathbf e_j(\theta),
\tag{7}
\]
a finite triangular recurrence. Its solutions are polynomials in \(\theta\) and converge to \(\mathbf e_i\) as \(\theta\to0\), by (4). The candidate arguments are proportional to \(\epsilon\) and therefore lie in the identity region for sufficiently small \(\epsilon\), establishing (7) for an actual run.

For any prescribed larger \(\epsilon\), rescale the state and field by \(f(\mathbf y)\mapsto\alpha f(\mathbf y/\alpha)\) as in the preceding theorem. This preserves its Lipschitz constant and normalized output error. Letting \(\theta\to0\) realizes the supremum \(\|\sum_i b_i\mathbf e_i\|_2\) to arbitrary accuracy for every prescribed \(\epsilon\). Thus the bound (2) is exact. Attainment by a single smooth field is not required or asserted in this Euclidean theorem.

Finally, coalescing equal full-profile classes and pruning invisible stages gives the canonical minimal tableau. As proved for the \(\ell^1\) theorem, every exact and perturbed run of the minimal tableau lifts to each equivalent raw tableau: copy the perturbation to every member of an equal-profile class, set invisible perturbations to zero, and use the intertwining identities \(AP=P\bar A,\ \mathbf b^TP=\bar{\mathbf b}^{\,T}\). These are norm-independent. Hence each raw actual minimax is at least the canonical one. The same statement follows for (1), either from (2) or directly by copying feasible error vectors across classes and setting invisible ones to zero. The minimal tableau itself has distinct full profiles, and (2) is sharp there. Stage permutation does not change (1). The zero-stage reduced series, if permitted, has minimax and SDP value zero. This proves both minimization statements. \(\square\)

## 2. When the Euclidean norm has the same worst case as the \(\ell^1\) norm

Write \(W(x)=|\mathbf b|^T(I-x|A|)^{-1}\mathbf1\), the absolute output-path polynomial. Inequality (3) always gives \(W_2(x)\le W(x)\).

A stage is visible if its output weight is nonzero or if a chain of nonzero matrix entries connects its slope to such an output. Form a signed undirected multigraph on the visible stages as follows:

* Join two distinct inputs \(j,k\) of any visible stage \(i\) for which \(a_{ij},a_{ik}\ne0\), labeling the edge by \({\rm sgn}(a_{ij}a_{ik})\).
* Join two distinct stages with \(b_j,b_k\ne0\), labeling that edge by \({\rm sgn}(b_jb_k)\).

The graph is consistent if signs \(\sigma_i\in\{-1,1\}\) can be assigned to its vertices so that every edge label is \(\sigma_j\sigma_k\), equivalently the product of labels around every cycle is \(+1\). Conflicting parallel edges count as an inconsistent cycle.

**Proposition.** For every \(x>0\),
\[
             W_2(x)=W(x)
 \quad\Longleftrightarrow\quad
             \text{the signed graph is consistent}.
\tag{8}
\]
In particular the strict inequality, if it holds, holds for every \(x>0\).

Let \(k_i=1+x\sum_{j<i}|a_{ij}|k_j\), so \(W(x)=\sum_i|b_i|k_i\). From (3), \(\|\mathbf e_i\|_2\le k_i\) at every stage. Equality in the output norm bound forces equality at each nonzero-output stage, then at each of its nonzero predecessors, recursively, since \(x>0\). Thus every visible stage has \(\|\mathbf e_i\|_2=k_i>0\), and triangle equality holds in every visible row and in the output. Equality in a Euclidean triangle inequality with nonzero summands means that their normalized directions agree after their respective signs. Consequently for each graph edge of label \(\ell\), the unit directions of \(\mathbf e_j,\mathbf e_k\) differ by the factor \(\ell\). Multiplying around a cycle proves consistency. Conversely consistent signs give feasible vectors \(\mathbf e_i=\sigma_i k_i\mathbf u\) for a fixed unit vector \(\mathbf u\), on visible stages, and zero vectors elsewhere. Every applicable triangle inequality is an equality and their output attains \(W\). Compactness of the SDP makes the inequality strict in the remaining case.

For example, take
\[
 A=\begin{pmatrix}0&0&0\\1&0&0\\1&-1&0\end{pmatrix},
 \qquad\mathbf b^T=(1/3,1/3,1/3).
\]
The three full stage profiles are distinct (their clock and \(A\mathbf c\) values suffice), but the signed graph is inconsistent. At \(x=1\),
\[
 W(1)=7/3,\qquad W_2(1)=(1+2\sqrt5)/3.
\]
For the second identity, after choosing \(\mathbf e_1,\mathbf e_2\), the third may be aligned with \(\mathbf e_1+\mathbf e_2\) and have norm \(1+\|\mathbf e_1-\mathbf e_2\|_2\). Then the output norm is at most
\[
 \frac{1+\|\mathbf e_1+\mathbf e_2\|_2+
                    \|\mathbf e_1-\mathbf e_2\|_2}{3}
 \le\frac{1+2\sqrt{\|\mathbf e_1\|_2^2+\|\mathbf e_2\|_2^2}}3
 \le\frac{1+2\sqrt5}3 .
\]
Orthogonal \(\mathbf e_1,\mathbf e_2\) of norms one and two attain equality. This is a strict norm-dependent difference in the exact minimax, not merely a difference between upper bounds.

## 3. Small-step Euclidean minimax often depends only on the stability polynomial

The following statement identifies another limitation of the Euclidean score without a fitted parameter or a numerical SDP solve.

**Theorem.** Suppose all \(b_i\ne0\), and every nonzero row satisfies
\[
 \sum_{j<i}a_{ij}\,{\rm sgn}(b_j)\ne0 .
\tag{9}
\]
Set \(S=\operatorname{diag}({\rm sgn}(b_i))\), and let \(D\) be the diagonal matrix of signs of the sums in (9), choosing \(+1\) on a zero row. Then on some interval \(0\le x\le x_0\) with \(x_0>0\),
\[
 W_2(x)=|\mathbf b|^T(I-xDAS)^{-1}\mathbf1 .
\tag{10}
\]
Consequently, if all output weights are positive and every nonzero row has positive abscissa, then on such an interval
\[
                   W_2(x)=\frac{R(x)-1}{x},
\tag{11}
\]
interpreted by polynomial continuation at zero. Here \(R\) is the usual scalar stability polynomial. In particular fixed-stability-polynomial tableaux satisfying these hypotheses cannot be distinguished by their small-\(x\) Euclidean slope minimax.

**Proof.** Write \(B=DAS\) and, for small \(x\ge0\), set
\[
 \mathbf k\coloneqq(I-xB)^{-1}\mathbf1,\qquad
 \mathbf v\coloneqq S\mathbf k,\qquad
 J\coloneqq|\mathbf b|^T\mathbf k .
\tag{12}
\]
As \(A\) is strictly lower triangular, these are polynomials in \(x\). All \(k_i\) are positive near zero. The signs in (9) persist near zero, so if \(r_i=|\mathbf a_i^T\mathbf v|\), then \(k_i=1+x r_i\). Thus \(G=\mathbf v\mathbf v^T\) is feasible in (1) and attains objective \(J^2\). The aim is to certify that it is globally maximizing, not merely a stationary rank-one candidate.

For every nonzero row let \(\tau_i=xk_i/r_i\), and put \(\tau_i=0\) on a zero row. The elementary inequality \(2r_i\sqrt q\le q+r_i^2\) for \(q\ge0\) gives, for every feasible \(G\),
\[
 G_{ii}-\tau_i\,\mathbf a_i^T G\mathbf a_i
 \le (1+xr_i)^2-\tau_i r_i^2=k_i .
\tag{13}
\]
For a zero row this is simply \(G_{ii}\le1\).

Define
\[
 \boldsymbol\mu\coloneqq J(I-x B^T)^{-1}|\mathbf b|,\qquad
 \lambda_i\coloneqq\mu_i/k_i,\qquad
 M\coloneqq\operatorname{diag}(\boldsymbol\lambda)-
       \mathbf b\mathbf b^T-\sum_i\lambda_i\tau_i\mathbf a_i\mathbf a_i^T .
\tag{14}
\]
All \(\lambda_i\) are positive for sufficiently small \(x\), since \(\mu_i(0)=(\sum_j|b_j|)|b_i|>0\). Also \(M\mathbf v=0\): the three terms in \(M\mathbf v\) are respectively \(S\boldsymbol\mu,-J\mathbf b,-xA^TD\boldsymbol\mu\), whose sum is zero by (14).

At zero, \(M(0)=(\sum_i|b_i|)\operatorname{diag}(|\mathbf b|)-\mathbf b\mathbf b^T\) is positive semidefinite with kernel exactly the span of \(S\mathbf1\), by weighted Cauchy–Schwarz. Delete the last coordinate. The resulting principal submatrix is positive definite at zero, so remains positive definite on a sufficiently small interval by continuity of its leading principal minors. For such \(x\) the last coordinate of \(\mathbf v\) is nonzero and \(M\mathbf v=0\). Subtracting a multiple of \(\mathbf v\) from any vector to make its last coordinate zero leaves its quadratic form unchanged; thus \(M\succeq0\).

Combining this fact with (13), for any feasible \(G\) we obtain
\[
 \mathbf b^T G\mathbf b
 \le\sum_i\lambda_i(G_{ii}-\tau_i\mathbf a_i^T G\mathbf a_i)
 \le\sum_i\lambda_i k_i
 =\sum_i\mu_i=J^2 .
\tag{15}
\]
The first inequality is \({\rm tr}(MG)\ge0\) for positive semidefinite \(M,G\); it also follows by expressing \(G\) as a Gram matrix and applying \(M\succeq0\) to each coordinate. The last equality is immediate from (12) and (14). This proves (10); for positive output weights and the indicated abscissae, \(D=S=I\), giving (11) by the scalar stability-polynomial formula. \(\square\)

### Classical RK4 and the three-eighths method

Classical RK4 has nonnegative entries and weights, so (8) gives \(W_2=W=(R-1)/x\) for all \(x\ge0\). The three-eighths method has a signed strictly lower triangular matrix,
\[
 A=\begin{pmatrix}
 0&0&0&0\\
 1/3&0&0&0\\
 -1/3&1&0&0\\
 1&-1&1&0
 \end{pmatrix},
 \qquad\mathbf b^T=(1/8,3/8,3/8,1/8).
\]
Its output graph requires the first two stage directions to align, whereas the third row requires them to be opposite. Hence \(W_2(x)<W(x)\) for every \(x>0\). Nevertheless the Euclidean minimax agrees exactly with that of classical RK4 for \(0\le x\le1/3\).

Here is an exact certificate of this specific interval, not an estimate from an SDP solver. With \(D=S=I\), the vectors in (12) and (14) obey
\[
 \mathbf k=(1,(x+3)/3,(x^2+2x+3)/3,(x+1)(x^2+3)/3)^T,
\quad
 \frac{\boldsymbol\mu}{J}=
 \left(\frac{(x+1)(x^2+3)}{24},
       \frac{x^2+2x+3}{8},\frac{x+3}{8},\frac18\right)^T .
\]
All \(\lambda_i>0\) for \(x\ge0\), and the row arguments \(r_2,r_3,r_4\) are \(1/3,(x+2)/3,(x^2+x+3)/3\). The leading principal minors of the first three rows and columns of (14), after removing strictly positive factors, have numerators
\[
\begin{split}
 P_1&=126-81x-102x^2-75x^3-51x^4-19x^5-5x^6-x^7,\\
 P_2&=216-306x-621x^2-516x^3-279x^4-78x^5-13x^6+x^8,\\
 P_3&=54-99x-132x^2-63x^3-17x^4+x^6 .
\end{split}
\]
More explicitly, those three minors are
\[
\begin{split}
 &\frac{(x+3)P_1}{576(x+2)(x^2+x+3)},\\
 &\frac{(x^3+4x^2+12x+24)P_2}{36864(x+2)(x^2+x+3)},\\
 &\frac{(x+1)(x^2+3)(x^3+4x^2+12x+24)^2P_3}
 {786432(x+2)(x+3)(x^2+x+3)(x^2+2x+3)} .
\end{split}
\]
On \(0\le x\le1/3\), dropping the final positive terms in \(P_2,P_3\) and bounding the negative terms at \(1/3\) gives respectively the positive lower bounds \(184088/2187,\ 16115/729,\ 307/81\). The exact rational-polynomial replay verifies these determinant identities and bounds. The argument of (15) therefore applies throughout this interval. Since both methods have the same stability polynomial,
\[
 W_{2,\rm RK4}(x)=W_{2,3/8}(x)
     =1+x/2+x^2/6+x^3/24
      \qquad(0\le x\le1/3).
\]

Thus even a mathematically exact, canonical Euclidean worst-case slope-perturbation measure may fail to distinguish signed cancellation at small step sizes. The absolute path polynomial remains sharp in \(\ell^1\), but neither quantity by itself certifies deterministic roundoff or nonlinear truncation accuracy. The theorem describes a specified perturbation model and exposes its norm dependence; it does not establish that this model is preferable for actual ODE workloads.
