# A realized failure of the intended-versus-stored stability distinction

This is a post hoc diagnosis of the largest failure in the signed global replay, not a newly sampled model, score fitting or a second RK solve. It identifies a concrete failure mode that should not be obscured by the high aggregate log-ratio skill.

The archived 9-stage seventh-order TanYam7 formula has very large cancelling coefficients. At q11 on the eight-step generalized Langevin memory drift, the observed exact-arithmetic intended truncation error is \(3.20\times10^{-12}\), but the mathematical stored-tableau conversion error is 136.095 and the native arithmetic error is 5002.421. Their final total is 4866.326. Signed first-order C6 prediction gives only .04456 and the independent-noise covariance model gives .002306. Halving the step in the **already archived** trajectory reduces total to .0147344, with coefficient and arithmetic errors .0166584 and .0116979. The full scorecard model fails catastrophically in that coarse low-format case, notwithstanding its broad comparative skill.

There is an exact reason to treat the *stored* stability polynomial separately from the intended one.

## Frozen fast-mode test

The deterministic memory model has a first position coordinate \(x\), a velocity coordinate \(v\), and three memory coordinates \(\mathbf m\), with
\[
 \begin{aligned}
 x'&=v,\\
 v'&=x-x^3+\sum_{i=1}^3\ell_i m_i,\\
 m_i'&=-\ell_i v-a_i m_i ,
 \qquad \boldsymbol\ell=(1,\tfrac12,\tfrac14),\quad
 \mathbf a=(1,4,16).
 \end{aligned}
\]
Its field Jacobian at any real state is
\[
 J=\begin{pmatrix}
 0&1&0&0&0\\
 k&0&1&1/2&1/4\\
 0&-1&-1&0&0\\
 0&-1/2&0&-4&0\\
 0&-1/4&0&0&-16
 \end{pmatrix},\qquad k=1-3x^2\le1.
\]
The characteristic polynomial is
\[
 P_k(\lambda)
 \coloneqq(\lambda^2-k)\prod_i(\lambda+a_i)
 +\lambda\sum_i\ell_i^2\prod_{j\ne i}(\lambda+a_j).
 \tag{1}
\]
For example, away from the denominators \(\lambda=0,-a_i\), write an eigenvector as \((\xi,\nu,\mathbf w)\), eliminate \(\nu=\lambda\xi\) and \(w_i=-\ell_i\lambda\xi/(\lambda+a_i)\) from its equations, and clear the denominators. The determinant identity then holds polynomially. Since \(P_k(-16)=-180\), independent of \(k\), and the product in its first term is positive at \(-15.99\),
\[
 P_k(-15.99)\ge P_1(-15.99)
  =\frac{1403177279863}{5000000000}>0.
\]
Thus every such Jacobian has a real eigenvalue \(\lambda\in(-16,-15.99)\).

Use the same stability polynomial definition as in the ordinary scorecard,
\[
 R(z)=1+\sum_{j=1}^{s} \mathbf b^{\mathsf T}\!A^{j-1}\mathbf 1\,z^j .
 \tag{2}
\]
For an exact frozen linear system \(y'=Jy\), an eigenvector at \(\lambda\) is multiplied by \(R(h\lambda)\). This test of the stored tableau nonetheless need not be a linearization of the **full nonlinear RK map**, whose stage Jacobians differ. It is a certified frozen-mode instability, not by itself a proof of the observed nonlinear blow-up.

The exact intended coefficient boxes and exact independently rounded binary tables give the following outward enclosures of \(R(h\lambda)\) over the entire closed root interval. The recurrence for the chain coefficients and the interval Horner evaluation are replayed with exact rational endpoint arithmetic.

| Tableau representation | Original \(h=1/32\) | Halved \(h=1/64\) |
|---|---|---|
| Intended | [.606462, .606789] | [.778782, .778941] |
| q11 stored | **[−2.851220, −2.846670]** | [−.109096, −.107867] |
| q24 stored | [.606072, .606399] | [.778682, .778841] |
| q53 and q113 stored | [.606462, .606789] | [.778782, .778941] |

At q11 the original grid is unequivocally unstable for this frozen fast linear mode. The intended tableau is stable there, as are the higher-format tables and the q11 half-step. This is not merely a change in the local coefficient defect magnitude: repeated propagation can cease to resemble the true-flow variational map used in the contextual predictor.

The practical conclusion is to evaluate the already defined absolute-stability geometry on the **actual stored tableau** when coefficient conversion is severe, especially for cancellation-prone methods. An ideal-arithmetic stability polynomial does not guarantee the same stability after low-format independent coefficient conversion. This is a change of representation in an existing measure, not an argument for fitting another intrinsic scalar or a guarantee that a frozen-Jacobian stability check resolves every nonlinear trajectory.
