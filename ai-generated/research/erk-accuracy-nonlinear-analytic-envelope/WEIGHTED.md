# Weighted analytic-jet extension and certificate computation

The same full-series sharpness theorem holds for a specified normalized derivative profile \(q_0=1,0\le q_k\le1\). Require \(\|D^k f(0)\|\le q_k\), and define
\[
\mathcal E_q(\rho)\coloneqq
\sum_t \frac{\rho^{|t|}}{\sigma(t)}
\left|\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!\right|
\prod_{v\in t}q_{\deg^+(v)}.
\tag{16}
\]
The upper proof simply retains the product of the derivative bounds in the elementary differential induction. The lower free-tree \ell^1 polynomial construction replaces each T_k basis output by q_k times its tree basis vector; then F_t is exactly the independent tree coordinate weighted by the displayed product. For all finite-dimensional normed spaces (unrestricted norm), (16) is the exact absolute finite-step supremum. It is not generally sharp for Euclidean norms. The same uniform convergence follows from q_k≤1. If q_k=0 for k>d, only trees with vertex arity≤d contribute.

For a polynomial model, use actual induced \ell^1 multilinear norms \(m_k=\|D^k f(y_0)\|_{\ell^1}\). For k≥1 the induced tensor norm is exactly the largest \ell^1 output norm over tuples of coordinate unit vectors: multilinear expansion proves the upper bound, basis tuple gives equality. For nonautonomous polynomial field augment time by t'=1; exact consistent RK clock then has zero error. With F=m_0, the largest length scale making the unit jet bound valid is \(L=\min_{k:m_k>0,k≥1}(F/m_k)^{1/k}\). In the constant-field case the minimum is empty and admissible L unbounded; that case is exact. In computation use a certified dyadic lower bound on L, so \(q_k=m_k L^k/F\le1\) holds exactly. The dimensionless radius is \(\rho=hF/L\), and dimensional error bound L times (16). Norm and derivative profile are explicit problem-side choices, not a parameter-free intrinsic metric.

The finite-step weighted coefficient masses can be grouped by vertex-outdegree counts without approximation: for each grade n, sum absolute conventional residuals separately for each tuple (m_0,m_1,...,m_d), then multiply by corresponding products of q and ρ^n. Absolute values remain *inside* the tree sum. This is not the earlier scalar signed isomeric grouping, which can cancel.

For an actual degree-d vector field profile, scalar majorant \(g_q(x)=\sum_{k=0}^d q_k x^k/k!\). The unsigned tableau comparison stages are
\(X_i=\rho\sum_{j<i}|a_{ij}|g_q(X_j)\), \(U_q=\rho\sum_i|b_i|g_q(X_i)\).
They are nonnegative polynomials in ρ with tree coefficient masses \(\sum_{|t|=n}|\mathbf b|^T\Phi_t(|A|)\prod q_{\deg}/\sigma(t)\). The exact flow's nonnegative scalar majorant solves \(v_q'=g_q(v_q)\), v_q(0)=0. Its nth power-series coefficient is \(\sum_{|t|=n}\prod q_{\deg}/(t!\sigma(t))\le1/n\). For a truncated residual sum through grade N, exact omitted absolute residual mass is bounded by (U_q minus its known grade≤N coefficient sum) plus (v_q minus its grade≤N sum). Both are nonnegative and dimension-independent. We compute the scalar flow coefficient tail through grade M=64 and upper bound the rest by ρ^(M+1)/((M+1)(1−ρ)). For the unrestricted unit analytic jet, g=e^x, exact scalar flow −log(1−ρ), unsigned nested exponentials; these can be enormous for cancellation-prone methods. A broad or numerically unresolved upper bound is an honest limitation, not a numerical value of the envelope or the observed ODE error.

The archived polynomial experiments measure physical RMS, not \ell^1. Thus \(\sqrt d\) times the archived RMS error is the physical Euclidean error and is no larger than the amplified state's \ell^1 bound. Comparing the archive's high-precision proxy (with its recorded reference and exact-step uncertainty) to our rigorous theoretical upper is a diagnostic, not a new rigorous actual-trajectory enclosure. The exact reference displacement enclosure can independently check the chord bracket. Within one model/state/step/order, the common F,L,ρ factors cancel in method error-ratio comparisons; no fitting.

## Affine increment quotient certificate

Use the entire numerator \(N(z)=(R(z)-e^z)/z\) and entire denominator \(D(z)=(e^z-1)/z\), both continued at zero. The denominator is nonzero for |z|<2π. Truncate their z series at grade M, with a uniform tail \(\sum_{k>M}B^k/(k+1)!\) on a shifted disk |z−a|≤r where B=|a|+r. This is bounded by the earlier exponential geometric tail of grade M+1 divided by B. After substituting z=a+rw, use squared polynomial modulus on |w|=1 as a real polynomial in (Re w+1)/2. For the centered disk, known exact initial numerator zeros may be removed by factoring a monomial in w (unit modulus on circle). Pad the polynomial coefficient list with zeros so both squared-modulus polynomials have equal Bernstein degree.

Normalize numerator and denominator polynomials by positive coefficient magnitude upper bounds S_N,S_D. On an interval where all denominator Bernstein coefficient lower bounds are positive, their exact polynomial squared-modulus quotient is a convex combination of paired coefficient ratios. Its upper bound is max_i hi(B_i)/lo(C_i), not separate maxima/minima. Let d be a lower bound for the square root of min denominator coefficient lower bounds, and t_N,t_D the normalized analytic tail bounds. If d>t_D, the quotient of the true entire magnitudes has upper bound
\[
\frac{S_N}{S_D}
\frac{\sqrt{\max_i\,\mathrm{hi}(B_i)/\mathrm{lo}(C_i)}+t_N/d}
{1-t_D/d}.
\]
Otherwise subdivide. Point lower bounds use the numerator lower and denominator upper. Dyadic de Casteljau subdivision and exact rational bound comparisons certify the global range; reevaluate original affine quotient independently at a maximizing witness. Equal real-coefficient R polynomials can share a cert only if exact identity is known, not from interval overlap. Archive already stores exact intended Euclidean input-relative error norm intervals. Multiply these by each method-independent norm ratio \(\|y_0\|_2/\|e^Z y_0-y_0\|_2\) from a certified matrix exponential. No RK numerical map is rerun; actual method-pair ratios are unchanged by the chosen denominator at a fixed model/state/step.
