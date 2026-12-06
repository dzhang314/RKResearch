# Sharp minimax interpretation of the absolute output-path polynomial

This addendum strengthens the Lipschitz bound in [the canonical conditioning polynomial theorem](../README.md). It concerns additive perturbations of computed stage slopes, with all other arithmetic exact. It is not a model of floating-point roundoff, coefficient quantization, or errors in stage arguments.

Let \((A,\mathbf b)\) be a real explicit Runge–Kutta tableau with \(s\) stages, and fix \(h>0\), \(L\ge0\), \(\epsilon>0\). For an autonomous smooth globally \(L\)-Lipschitz vector field on a finite-dimensional \(\ell^1\) space, compare the unperturbed and perturbed steps from the same initial value. The latter uses
\[
 \mathbf K_i=f\left(\mathbf y_0+h\sum_{j<i}a_{ij}\mathbf K_j\right)+\boldsymbol\eta_i,\qquad
 \|\boldsymbol\eta_i\|_1\le\epsilon .
\]
Define the worst-case normalized output error by
\[
 E_\epsilon(A,\mathbf b;h,L)\coloneqq
 \sup_{d,f,\mathbf y_0,\boldsymbol\eta_1,\ldots,\boldsymbol\eta_s}
 \frac{\|\mathbf y_1^{\rm pert}-\mathbf y_1^{\rm exact}\|_1}{h\epsilon},
\tag{1}
\]
where the supremum ranges over the stated fields in all finite dimensions \(d\).

**Theorem.** Write \(W(x)=|\mathbf b|^T\!(I-x|A|)^{-1}\mathbf1\). Then \(E_\epsilon\le W(hL)\) for every tableau. If its full profiles \((\boldsymbol\Phi_t(A)_i)_t\) are pairwise distinct, then
\[
                       E_\epsilon(A,\mathbf b;h,L)=W(hL)
\tag{2}
\]
for every \(\epsilon>0\). In fact, one fixed smooth globally \(L\)-Lipschitz field attains the bound for every sufficiently small positive \(\epsilon\).

If \((\bar A,\bar{\mathbf b})\) is the canonical minimal realization of a full ERK series, then
\[
 \inf_{\substack{(A,\mathbf b)\ {\rm ERK}\\
                 \text{same full rooted series}}}
 E_\epsilon(A,\mathbf b;h,L)
 =
 |\bar{\mathbf b}|^T\!(I-hL|\bar A|)^{-1}\mathbf1
\tag{3}
\]
for every \(\epsilon>0\). The infimum is attained at the minimal realization.

## Proof of (2)

Writing \(d_i\) for the norm of the \(i\)th stage-slope difference gives
\[
 d_i\le\epsilon+hL\sum_{j<i}|a_{ij}|d_j .
\]
Solving this triangular inequality and applying the output row yields \(h\epsilon W(hL)\). For \(L=0\), the constant zero vector field and scalar perturbations \(\eta_i=\epsilon\,{\rm sgn}(b_i)\) attain it. Assume \(L>0\) below.

### Separate the unperturbed stage arguments

For every pair of distinct stage profiles there is a rooted tree \(t\) for which the two components of \(A\boldsymbol\Phi_t(A)\) differ. Otherwise the recursion for Butcher weight vectors, using extension and rooted sum, would give identical components of every \(\boldsymbol\Phi_t(A)\).

Choose finitely many such separating trees and include the one-vertex tree and all their subtrees. Introduce a coordinate \(x_t\) for each tree in the resulting set. Let
\[
 g_t(\mathbf x)\coloneqq \prod_{u\ \text{child of the root of }t}x_u ,
\tag{4}
\]
with repeated children counted with multiplicity and empty product one.

Starting from \(\mathbf x=0\), the stage slope and argument for the coordinate \(t\), when ERK is applied to \(\mathbf x'=\lambda\mathbf g(\mathbf x)\), are respectively
\[
 \lambda(h\lambda)^{|t|-1}\boldsymbol\Phi_t(A)_i,
 \qquad (h\lambda)^{|t|}(A\boldsymbol\Phi_t(A))_i.
\]
These formulas follow by induction on the size of the tree. Thus the unperturbed arguments \(\mathbf x_i\) are pairwise distinct for every \(\lambda>0\).

Multiply \(\mathbf g\) by a smooth compactly supported cutoff equal to one near zero, then multiply by \(\lambda\). For sufficiently small \(\lambda>0\) all the displayed arguments stay in the region where the cutoff is one, so they are unchanged. The resulting smooth field \(\mathbf g_0\) has global \(\ell^1\)-Lipschitz constant at most \(L/2\), by reducing \(\lambda\) if necessary.

### Attain the path bound with only \(s\) further coordinates

Use \(s\) new coordinates \(\mathbf z\), with standard basis \(\mathbf e_i\). Define the rank-one linear maps
\[
 S_i\mathbf z\coloneqq
 \mathbf e_i\sum_{j<i}{\rm sgn}(a_{ij})z_j .
\tag{5}
\]
Their induced \(\ell^1\) operator norms are at most one. Choose smooth functions \(\varphi_i(\mathbf x)\) with pairwise disjoint compact supports, values in \([0,1]\), and \(\varphi_i(\mathbf x_i)=1\). Put
\[
 B(\mathbf x)\coloneqq L\sum_i\varphi_i(\mathbf x)S_i.
\tag{6}
\]
Then \(\|B(\mathbf x)\|_{1\to1}\le L\). Its derivative has some finite uniform operator bound \(C\), so that
\(\|DB(\mathbf x)[\mathbf v]\|_{1\to1}\le C\|\mathbf v\|_1\).

Choose a smooth coordinatewise saturation \(\boldsymbol\chi\) which equals the identity near zero, satisfies \(\|D\boldsymbol\chi\|_{1\to1}\le1\), and has \(\|\boldsymbol\chi(\mathbf z)\|_1\le\rho\) everywhere, where \(C\rho\le L/2\). Such a scalar saturation is the integral from zero of a smooth compactly supported function valued in \([0,1]\), identically one near zero; choose each support sufficiently short. The full vector field is
\[
 f(\mathbf x,\mathbf z)\coloneqq
 (\mathbf g_0(\mathbf x),B(\mathbf x)\boldsymbol\chi(\mathbf z)).
\tag{7}
\]
On the \(\ell^1\) direct sum its derivative satisfies
\[
 \|Df(\mathbf x,\mathbf z)[\mathbf v,\mathbf w]\|_1
 \le (L/2+C\rho)\|\mathbf v\|_1+L\|\mathbf w\|_1
 \le L\|(\mathbf v,\mathbf w)\|_1 ;
\]
hence it is globally \(L\)-Lipschitz.

Start at \((0,0)\) and perturb the \(i\)th stage slope by \((0,\epsilon\mathbf e_i)\). The baseline arguments remain \(\mathbf x_i\), and the exact \(\mathbf z\) stage slopes are zero. For all sufficiently small \(\epsilon>0\), the perturbed \(\mathbf z\) stage arguments remain in the identity region of \(\boldsymbol\chi\). Indeed the candidate slopes below are proportional to \(\epsilon\), so their finitely many arguments eventually lie there. They then solve the explicit stage recurrence, and its solution is unique.

The perturbed \(\mathbf z\) stage slopes have the form \(k_i\mathbf e_i\), where (5) gives
\[
 k_i=\epsilon+hL\sum_{j<i}|a_{ij}|k_j\ge0,\qquad
 \mathbf k=\epsilon(I-hL|A|)^{-1}\mathbf1 .
\]
The output difference has only \(\mathbf z\) components, namely \(h b_i k_i\) in coordinate \(i\). Its norm is exactly \(h\epsilon W(hL)\). No separate coordinate for each directed path is required.

For any larger prescribed \(\epsilon\), take a positive \(\epsilon_*\) in the identity regime and replace \(f(\mathbf y)\) by \(\alpha f(\mathbf y/\alpha)\), with \(\alpha=\epsilon/\epsilon_*\), while scaling the perturbations by \(\alpha\). Lipschitzness is unchanged and both exact and perturbed stages and outputs scale by \(\alpha\). This proves (2) for every \(\epsilon>0\), allowing the field to depend on the prescribed \(\epsilon\).

## Proof of (3): lifting through both canonical reductions

The canonical minimal realization theorem gives the same reduced tableau, up to stage permutation, for every realization of its full rooted series. It is obtained by coalescing equal full-profile classes and then retaining only stages with a nonzero path to the output.

First lift through the principal restriction to the visible set. Rows of visible stages have zero entries into invisible stages, and invisible stages have zero output weights. Consequently any exact or perturbed run of the restricted tableau gives exactly the visible part of a run on the larger coalesced tableau when its perturbations are copied to visible stages and set to zero elsewhere. Invisible-stage values cannot affect either output.

For the coalescence step write \(\pi\) for the stage-label map and \(P_{i\alpha}=\mathbf1_{\pi(i)=\alpha}\) for its membership matrix. The original and grouped data obey \(AP=P\widetilde A\) and \(\mathbf b^TP=\widetilde{\mathbf b}^{\,T}\). Assign perturbation \(\boldsymbol\eta_{\pi(i)}\) to every stage \(i\) in the corresponding class. If the grouped slopes are \(\widetilde{\mathbf K}\), then \(P\widetilde{\mathbf K}\) satisfies the original stage equations, since
\[
 A P\widetilde{\mathbf K}=P\widetilde A\widetilde{\mathbf K}
\]
and the nonlinear evaluation is coordinatewise on stage labels. Uniqueness of the explicit stage recurrence makes these the original slopes. The output equality follows from the weight identity. This reasoning applies also to the unperturbed run. The lifted perturbations all obey the same norm bound.

The minimal tableau has distinct full profiles, so its sharp experiment lifts to every equivalent tableau. Its \(E_\epsilon\) is therefore a lower bound for all of them. The minimum is attained on that tableau by (2). The zero-stage reduced series, if allowed, has identically zero output and \(W=0\); the same conclusion holds trivially.

The result is specific to the independently perturbed stage-slope model and to the \(\ell^1\) minimax problem. In particular, no universal sharpness in a fixed Euclidean dimension and no quantitative prediction of deterministic IEEE roundoff is asserted.
