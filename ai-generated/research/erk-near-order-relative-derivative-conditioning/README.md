# First- and second-order relative coefficient sensitivity of the stability polynomial

The absolute output-path obstruction has an intrinsic derivative-based consequence. It concerns exactly specified independent relative perturbations of the Butcher coefficients, not arbitrary implementation choices.

For a real or ordered-field \(p\)-stage explicit tableau, let
\[
 R(z)=1+z\,\mathbf b^T(I-zA)^{-1}\mathbf1.
\]
Independently scale every lower-triangular coefficient and output weight by \(1+u_e\). Write the resulting stability polynomial as \(\mathcal R(\mathbf u,z)\), with each \(u_e\) indexing one tableau entry. Let \(\|f\|_{\mathrm{coef}}\) be the maximum absolute coefficient of a polynomial in \(z\), and define
\[
 \begin{aligned}
 H_1&\coloneqq\max\left(1,\max_e\|[u_e]\mathcal R\|_{\mathrm{coef}}\right),\\
 H_2&\coloneqq\max\left(H_1,\max_{e\ne f}
                         \|[u_eu_f]\mathcal R\|_{\mathrm{coef}}\right).
 \end{aligned}
 \tag{1}
\]
These are first- and second-order relative coefficient sensitivities. In calculus notation the edge derivative is \(a_{ij}\partial R/\partial a_{ij}\), and the two-entry mixed derivative is the corresponding product of coefficients times the ordinary mixed partial derivative. Definition (1) is algebraic and meaningful when a coefficient is zero. It introduces no step size, norm on state-space vectors, or sign/rounding convention.

**Theorem.** For every fixed \(p\ge5\), there are positive rational constants \(K_p,K'_p\) such that
\[
 \boxed{H_2\,\delta_{\mathrm{sp}}^{p-4}\ge K_p,\qquad
        H_1^2\,\delta_{\mathrm{sp}}^{p-4}\ge K'_p.}
 \tag{2}
\]
Here \(\delta_{\mathrm{sp}}\) is the maximum factorial-cleared residual over the two spine families \(A^r C^j A^k\mathbf1,\ C^r A^k C^j\mathbf1\) through \(p\), as in the absolute-output-path theorem. Both bounds hold over arbitrary ordered fields. Over the reals, the first bound is sharp: under \(H_2\le B\), the best full or spine residual has rate \(\Theta_p(B^{-1/(p-4)})\).

The first-order bound alone is not claimed sharp. It demonstrates that the sensitivity to infinitesimal coefficient perturbations must itself diverge; the sharp second-order statement does not require this divergence to be captured by first derivatives alone.

## 1. The short-path conclusion of the previous proof

Recall
\[
 W=\max\left(1,|\mathbf b|^T\sum_{\ell=0}^{p-1}|A|^\ell\mathbf1\right).
\]
The finite proof of the absolute-output-path theorem in fact establishes the following more precise intermediate statement. For sufficiently small \(\delta=\delta_{\mathrm{sp}}\), there are stage indices \(j<i\), a length \(\ell\in\{1,2,3\}\), and endpoint polynomial masks \(U,V\), such that
\[
 |b_i(A^\ell)_{ij}U(c_i)V(c_j)|\ge\frac1{2p!},
 \qquad
 |U(c_i)V(c_j)|\le G_p\delta^{p-4}.
 \tag{3}
\]
The constant \(G_p\) is rational. Whenever \(\ell=3\), the chosen pair has \(i-j=3\). This follows directly from Sections 4–5 of that proof: the selected main term remains after the uniformly small rational correction terms are subtracted. The length-three pairs in Sections 4.1–4.2 are consecutive three-edge paths; the other cases use one or two edges. In particular
\[
               |b_i(A^\ell)_{ij}|\,\delta^{p-4}
                      \ge\frac1{2p!\,G_p}.
 \tag{4}
\]
No other property of \(W\) is used in deriving (3).

We will bound the absolute weighted path in (4) by \(H_2\), and separately by \(H_1^2\).

## 2. Mixed derivative coefficients isolate short paths

The scalar stability polynomial has a particularly simple path expansion. For every increasing nonempty list of stages \(j_0<\cdots<j_\ell\), its monomial contribution is
\[
        z^{\ell+1}b_{j_\ell}
             \prod_{v=1}^{\ell}a_{j_v,j_{v-1}} .
 \tag{5}
\]
The empty-edge list contributes \(zb_{j_0}\). Each distinct coefficient is used at most once in a monomial, and the list of its edge variables and final weight determines the path uniquely.

The coefficient \([u_e]\mathcal R\) retains exactly the paths containing coefficient \(e\). Similarly \([u_eu_f]\mathcal R\), for \(e\ne f\), retains exactly the paths containing both. It follows that every coefficient of every polynomial in (1) is a sum of signed path contributions. Therefore
\[
                             H_1\le H_2\le W .
 \tag{6}
\]

Conversely, the paths needed in (3) have exact derivative interpretations:
- For \(\ell=1\), \(b_i a_{ij}\) is the coefficient of \(z^2\) in the relative derivative with respect to the edge \(j\to i\).
- For \(\ell=2\), each summand \(b_i a_{ik}a_{kj}\), \(j<k<i\), is the coefficient of \(z^3\) in the mixed relative derivative with respect to its two edges. Thus \(|b_i(A^2)_{ij}|\le p H_2\).
- For a consecutive length-three path \(i=j+3\), choose its first and last edges \(j\to j+1\) and \(j+2\to j+3\). A path containing both must also connect \(j+1\) to \(j+2\), with that very edge because no stage lies between them. If its length is three, no other edge can occur. Consequently
\[
 b_{j+3}a_{j+3,j+2}a_{j+2,j+1}a_{j+1,j}
\]
is the coefficient of \(z^4\) in the corresponding mixed derivative, exactly.

In all three cases \(|b_i(A^\ell)_{ij}|\le p H_2\). Combining with (4) proves the first inequality of (2) for small \(\delta\), with a rational constant. For larger \(\delta\), use \(H_2\ge1\).

The balanced Hermite rational families attain \(\delta_{\rm full}=O_p(W^{-1/(p-4)})\) with the explicit parameter estimates from the preceding theorem. By (6) they attain the same upper residual envelope under an \(H_2\) cap. Together with (2) and \(\delta_{\mathrm{sp}}\le\delta_{\rm full}\), this gives the asserted sharp rate over \(\mathbb R\).

## 3. First-order sensitivity alone must also diverge

Let
\[
 \kappa=[z^p]R(z)=b_p\prod_{j=1}^{p-1}a_{j+1,j}.
\]
The chain residual gives \(|p!\kappa-1|\le\delta\), so for \(\delta\le1/2\) every adjacent factor and \(\kappa\) is nonzero and \(|\kappa|\ge1/(2p!)\).

Write the forward and backward internal polynomials, without an output factor \(z\), as
\[
 P_j(z)=((I-zA)^{-1}\mathbf1)_j,\qquad
 Q_i(z)=(\mathbf b^T(I-zA)^{-1})_i .
\]
Their leading coefficients are the unique adjacent paths
\[
 \alpha_j=\prod_{v=1}^{j-1}a_{v+1,v},\qquad
 \beta_i=b_p\prod_{v=i}^{p-1}a_{v+1,v}.
\]
Thus \(\alpha_i\beta_i=\kappa\). Normalize
\[
 F_j=P_j/\alpha_j,\qquad G_i=Q_i/\beta_i,\qquad
 \widetilde a_{ij}=a_{ij}\alpha_j/\alpha_i .
 \tag{7}
\]
Both polynomial factors are monic (degrees \(j-1\) and \(p-i\)), so their coefficient norms are at least one. The constant terms are \(F_j(0)=1/\alpha_j\) and \(G_i(0)=b_i/\beta_i\), and every adjacent normalized edge is one.

The first relative edge derivative factors as
\[
 [u_{ij}]\mathcal R
   =z^2 a_{ij} Q_i(z)P_j(z)
   =\kappa z^2 \widetilde a_{ij} G_i(z)F_j(z).
 \tag{8}
\]
This follows from differentiating the finite inverse polynomial, or by concatenating the paths before and after the selected edge.

We need one elementary coefficient-norm fact over ordered fields. For polynomials \(f,g\) of degrees at most \(p\),
\[
       \|f\|_{\mathrm{coef}}\|g\|_{\mathrm{coef}}
           \le L_p\|fg\|_{\mathrm{coef}},
 \qquad L_p=(p+1)^2(2p+1)^{4p+1}.
 \tag{9}
\]
Indeed on any \(p+1\) nodes chosen from \(0,1,\ldots,2p\), Lagrange interpolation bounds the coefficient norm of a polynomial by \((p+1)(2p+1)^p\) times its largest value there. The integer-node denominators have magnitude at least one, and each cardinal numerator's coefficient mass is at most \((2p+1)^p\). Hence each of \(f,g\) has at most \(p\) grid values strictly less than its coefficient norm divided by \((p+1)(2p+1)^p\). There is a common grid node with both values at least these magnitudes. At that node \(|fg|\le(2p+1)^{2p+1}\|fg\|_{\mathrm{coef}}\). This proves (9) without compactness, complex roots or an Archimedean assumption.

From (8)–(9),
\[
 |\widetilde a_{ij}|\|G_i\|_{\mathrm{coef}}\|F_j\|_{\mathrm{coef}}
                  \le L_p H_1/|\kappa|.
 \tag{10}
\]
For a two-edge path \(j\to k\to i\), telescope the normalized coefficients to write its weighted product as
\[
 b_i a_{ik}a_{kj}
   =\kappa\,G_i(0)\widetilde a_{ik}\widetilde a_{kj}F_j(0).
\]
Apply (10) to the first edge, using the other monic factor's norm at least one, to bound
\(|\widetilde a_{kj}F_j(0)|\le L_pH_1/|\kappa|\). Apply it to the last edge to bound \(|G_i(0)\widetilde a_{ik}|\) by the same quantity. The weighted two-edge product is thus at most \(L_p^2 H_1^2/|\kappa|\le 2p!L_p^2H_1^2\).

For a consecutive three-edge path the middle normalized edge equals one. The same first/last edge argument bounds its entire weighted product by the identical quantity. A one-edge path is already bounded by \(H_1\) through its \(z^2\) derivative coefficient. Summing at most \(p\) intermediate-index choices for length two yields, for every path pair appearing in (3),
\[
                   |b_i(A^\ell)_{ij}|
                     \le 2p!\,p\,L_p^2 H_1^2.
\]
Equation (4) proves the second inequality of (2) for small \(\delta\). Again large \(\delta\) follows from \(H_1\ge1\).

## 4. Interpretation and limitations

For an infinitesimal independent relative coefficient perturbation, the first-order variation of each scalar stability coefficient is controlled by the polynomials in \(H_1\). Mixed second-order terms are measured by \(H_2\). Equation (2) shows that the corresponding coefficient sensitivity is forced to grow if a \(p\)-stage ordinary explicit tableau approaches order \(p\ge5\). The second-order measure has the exact optimal rate, rather than only an absolute path majorant.

This is a condition measure, not a universal realized roundoff-error prediction. Actual rounded coefficients need not realize their worst perturbation signs, and nonlinear ODEs have other error sources. Equivalent numerical implementations can also propagate intermediate rounding differently. The chosen coefficient norm is unambiguous in the standard scalar stability polynomial; replacing it with any fixed degree-\(p\) norm changes only constants, not the rates.

The exact replay independently checks the path expansion, first derivative factorization, every short mixed derivative extraction, adjacent normalization and \(H_2\le W\) for several rational signed tableaux including zero nonadjacent entries. The all-order and arbitrary-ordered-field conclusions follow from the proof, not from this finite replay. No Lean claim.

Independent review: the benchmark lane audited all four sections, including exact mixed path extraction, sharp-envelope transfer, the arbitrary-ordered-field coefficient-norm inequality, and the normalized first/last edge estimates. No gap identified.
