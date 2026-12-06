# Nonpolynomial extensions of the signed local-error certificate

The problem is to enclose the mathematical one-step error of a specified RK tableau on a specified vector field, without enumerating rooted trees. The prior polynomial certificate used the exact finite composition of the field with retained signed stage-state polynomials. For nonpolynomial fields we can keep a finite signed Taylor expansion of each composition and certify its remaining part. There are two distinct approaches: an analytic coefficient-space majorant, and a real weighted Taylor tube which needs only finitely many derivatives. Neither is an intrinsic tableau score.

## 1. Analytic expression majorants

Translate the initial state and time to zero. For each scalar analytic expression \(u\), write its constant value as \(c\), and let \(G\) be a nonnegative power series in the absolute masses of the coordinate increments which coefficientwise majorizes the nonconstant terms of its multivariate Taylor expansion. If two expressions have data \((c,G)\) and \((d,H)\), then their sum and product admit the data
\[
 (c+d,G+H),\qquad
 (cd,|c|H+|d|G+GH).                                      \tag{1}
\]
Negation changes only the constant. Coordinate increments start with their corresponding independent nonnegative variable; constants have majorant zero.

For the following elementary analytic nodes the indicated centered majorants follow from their scalar Taylor expansions:
\[
\begin{array}{c|c}
\text{node}&\text{centered majorant}\\ \hline
1/u& G/(|c|(|c|-G))\\
\exp u& e^c(\exp G-1)\\
\sqrt u& \sqrt c(1-\sqrt{1-G/c})\\
\log u&-\log(1-G/c)\\
\sin u&|\sin c|(\cosh G-1)+|\cos c|\sinh G
\end{array}                                               \tag{2}
\]
For reciprocal require \(c\ne0,G<|c|\); for square root and logarithm require \(c>0,G<c\). In the square-root formula the absolute values of the nonconstant binomial coefficients sum to \(1-\sqrt{1-v}\) for \(0\le v<1\). All these majorants have nonnegative coefficients when expressed in the coordinate increments. Certified positive lower values for denominators and upper values for constant magnitudes preserve the majorization. Applying (1) and (2) through the expression determines an explicit computable positive power series; no multivariate derivative tensors need be enumerated. The majorant depends on the expression used, and equivalent analytic expressions may have different tightness.

For a vector field, sum the centered coordinate majorants, denoting the result by \(G_f\). For known vector polynomials \(\mathbf{p}\) with zero constants, substitute the polynomials of absolute coordinate coefficients, obtaining a nonnegative univariate series \(B(z)\). In the nonautonomous case the independent variable is included, with its exactly known clock polynomial. If the scalar evaluation \(B(r)\) is finite, the signed composition of the field through degree \(M\) has omitted coefficient mass bounded by
\[
 C\coloneqq B(r)-\sum_{k=0}^M [z^k]B(z)r^k .              \tag{3}
\]
Outward evaluation of the two terms in (3) is rigorous **only when both evaluate the same fixed positive majorant**. In particular, fixing outward dyadic constants in (2) and input coefficient magnitudes before both evaluations avoids subtracting unrelated upper bounds.

For an unknown physical-state input tail \(\mathbf{d}\), let \(s_j\) be the absolute coefficient mass of each retained coordinate, and let \(\delta\) bound the total \(\ell^1\) coefficient mass of the tail. Since every coordinate tail is bounded by \(\delta\), the difference of field compositions is bounded by
\[
 \Delta(\delta)\coloneqq
 G_f(\mathbf{s}+\delta\mathbf{1})-G_f(\mathbf{s}).          \tag{4}
\]
For time-dependent fields leave the clock coordinate unchanged in (4). This follows by expanding each changed monomial before taking absolute values; the nonnegative multivariate majorant coefficients dominate the scalar differences. The difference starts in degree \(N+1\) if the input tail does. Formula (4) is potentially conservative because it allows every coordinate its own copy of the total tail. A sharper bound follows directly from the \(\ell^1\) constraint. For nonnegative coordinate tail masses \(d_j\) with \(\sum d_j\le\delta\), every partial derivative of the positive majorant is coordinatewise nondecreasing. Hence
\[
 G_f(\mathbf s+\mathbf d)-G_f(\mathbf s)
 \le\delta\max_j\partial_jG_f(\mathbf s+\delta\mathbf1),   \tag{4a}
\]
where only physical state coordinates are differentiated. Take the smaller of this and (4). The right-hand side of (4a) is asymptotically exact for the supremum of the *positive majorant* over that simplex as \(\delta\to0\): concentrate the perturbation in a coordinate of maximal derivative. This is not an assertion of sharpness for the original vector field or finite perturbations. The derivatives can be computed by first-order scalar dual jets of the same positive expression. Positive factorized computation or sufficient interval precision avoids cancellation in the original difference.

Equations (3) and (4) replace the finite polynomial composition and multilinear derivative majorant in the earlier signed-tail proof. In particular, let \(K_i\) be the actual signed slope polynomial through degree \(M\ge N\) on the stage-state polynomial \(\mathbf{p}_i\) through degree \(N\). With \(C_i\) from (3), define
\[
 \begin{aligned}
 T_i&\coloneqq\|[K_i]_{\ge N}\|_r+C_i,\\
 \delta_i&\coloneqq r\sum_{j<i}|a_{ij}|\epsilon_j,\qquad
 \epsilon_i\coloneqq T_i+\Delta_i(\delta_i).
 \end{aligned}                                            \tag{5}
\]
The stage and slope tails satisfy the previous bounds by stage induction. The flow polynomial \(\mathbf{p}\) through \(N\) has an integrated composition \(\widehat{\mathbf y}= \int_0^z K(u)\,du\). Bound the mass of its residual integral by
\[
 V\coloneqq\|[\widehat{\mathbf y}]_{>N}\|_r+
               \frac{rC}{M+2}.                           \tag{6}
\]
Any certified \(U\ge0\) obeying
\[
 V+\frac r{N+2}\Delta(U)\le U                             \tag{7}
\]
proves absolute convergence of the formal flow by induction on successive coefficient sums, as in the polynomial theorem. All majorants must be finite at their arguments. The flow tail beyond the integrated signed polynomial is at most \(r\Delta(U)/(N+2)+rC/(M+2)\), with the two terms starting in degrees \(N+2\) and \(M+2\), respectively. The RK output has the analogous two terms \(r\sum|b_i|\Delta_i(\delta_i)\) and \(r\sum|b_i|C_i\). Their sum bounds the error of the enriched signed local-error polynomial. At smaller steps the two contributions scale with their respective grades.

## 2. Real weighted Taylor tubes

Absolute convergence of the Taylor series at the step is not required for a real one-step error enclosure. In normalized time \(\theta=h/r\), \(0\le\theta\le1\), let \(\mathbf{p}_i(\theta)\) be the actual stage Taylor polynomial through degree \(N\). Include the exact stage clock \(t_0+c_i r\theta\) in the field evaluation. Let \(K_i\) be the degree-\(M\) Taylor polynomial about zero of the resulting slope, with \(M\ge N\). If the composition has \(M+1\) derivatives on the real interval, Taylor's theorem gives
\[
 \|f(t_0+c_i r\theta,\mathbf y_0+\mathbf p_i(\theta))
       -K_i(\theta)\|\le C_i\theta^{M+1}.                \tag{8}
\]
One can compute \(C_i\) by interval automatic differentiation: the coefficient of a formal scalar perturbation of degree \(M+1\) at a Taylor variable whose constant term ranges over a real subinterval encloses the derivative divided by \((M+1)!\) at every point of that interval. A finite partition of \([0,1]\) and the maximum of the resulting derivative norm bounds suffice. This use of Taylor's real remainder theorem does not assume convergence of a formal interval series.

With the coefficient norms taken in normalized time at radius one, define \(T_i\) and \(\delta_i\) as in (5). Let \(L_i\) bound the state Lipschitz constant on the tube of radius \(\delta_i\) around \(\mathbf p_i([0,1])\), with time held at its actual clock. Require the tube to be within the domain and to contain the line segment needed for the mean-value inequality. Define
\[
 \epsilon_i\coloneqq T_i+L_i\delta_i .                     \tag{9}
\]
Induction gives, pointwise,
\[
 \|\mathbf{x}_i(\theta)-\mathbf p_i(\theta)\|
       \le\delta_i\theta^{N+1},\qquad
 \|f_i(\theta)-[K_i]_{\le N-1}(\theta)\|
       \le\epsilon_i\theta^N .
\]
Indeed, each state bound follows by multiplication of the previous slope tails by \(r\theta\); the new slope bound follows by (8) and the verified tube Lipschitz bound. This also certifies that the actual stage path is defined. No complex-domain coefficient mass is used.

For the exact flow, use \(\mathbf p\) and \(\widehat{\mathbf y}(\theta)=r\int_0^\theta K(u)\,du\) with \(V\) from (6), now a real weighted residual bound:
\[
 \left\|r\int_0^\theta f(t_0+ru,\mathbf y_0+\mathbf p(u))\,du
                 -\mathbf p(\theta)\right\|
       \le V\theta^{N+1}.                                \tag{10}
\]
The low coefficients cancel since \(\mathbf p\) contains the exact solution coefficients. Consider the closed ball of continuous errors \(\mathbf e(\theta)\) with weighted norm \(\sup_{0<\theta\le1}\|\mathbf e(\theta)\|/\theta^{N+1}\le U\). If \(L_U\) bounds the state Lipschitz constant on the radius-\(U\) tube and
\[
 V+\frac{rL_U}{N+2}U\le U,\qquad \frac{rL_U}{N+2}<1,     \tag{11}
\]
the usual Volterra integral map relative to \(\mathbf p\) preserves this ball and is a contraction in the weighted norm. The factor \(1/(N+2)\) is exact integration of the weight \(u^{N+1}\). Completeness follows from the weighted uniform norm (the actual errors extend continuously to zero). Thus the unique IVP solution exists on the interval in the tube and its displacement differs from \(\mathbf p\) by at most \(U\theta^{N+1}\). If \(V=0\), the zero residual already proves the exact polynomial solution directly.

By (8), (9), and this flow bound, the enriched signed error polynomial \(r\theta\sum b_iK_i(\theta)-\widehat{\mathbf y}(\theta)\) differs from the actual local error by at most
\[
 \begin{split}
 &\left(r\sum_i|b_i| L_i\delta_i+
                \frac{rL_U U}{N+2}\right)\theta^{N+2}\\
 &\quad+\left(r\sum_i|b_i| C_i+\frac{rC}{M+2}\right)
                 \theta^{M+2}. 
 \end{split}                                             \tag{12}
\]
This is the real-domain counterpart of the analytic certificate. It is sufficient for finite smoothness along the retained paths and locally Lipschitz dependence on the state in the certified tubes. The same statement on a negative-time interval uses the corresponding Taylor remainder and clock intervals. The exact RK point may again be evaluated directly to remove the stage portion of (12) when only one step size is of interest.

## 3. Relation to validated Taylor integration

These are applications of classical power-series majorant arguments, Taylor remainder bounds, and contraction/defect estimates. They are not claimed as new validated-integration theory. The useful RK-specific feature is combining the actual signed tableau and flow composition polynomials before taking the norm of the unresolved tails.

For comparison, the same integrated residual bound \(V\) and a Lipschitz bound \(L_U\) give a standard sufficient unweighted Grönwall tube condition \(V\exp(rL_U)\le U\). The weighted condition (11) retains the known order of vanishing of the error. At small \(rL_U/(N+2)\), its multiplier \(1/(1-rL_U/(N+2))\) is often close to one. This is a like-for-like comparison only when both use the same residual and tube bounds. A validated Taylor integrator can itself exploit vanishing residuals, subdivision, sharper real Taylor models, interval dependency control, and adaptive step/degree selection, so neither formula establishes universal superiority. The previous analytic holdout reference method validates a high-degree candidate by real residual Taylor remainders and an unweighted Lipschitz tube; here its independently certified endpoint is used only to check the lower-degree certificate.

The analytic coefficient majorant gives an absolute series convergence certificate, whereas the real tube only establishes a real IVP enclosure and may succeed beyond the Taylor radius in the complex plane. Both depend on the actual vector field and its representation. Neither is a problem-independent RK accuracy measure or a predictor of floating execution.


## 4. Why the finite-smoothness distinction matters

As a synthetic mathematical control, define the smooth scalar autonomous field
\[
 f(y)\coloneqq1+\psi(y),\qquad
 \psi(y)\coloneqq
 \begin{cases}
 e^{-1/y^2},&y>0,\\
 0,&y\le0.
 \end{cases}                                              \tag{15}
\]
All derivatives of \(\psi\) at zero vanish: its derivatives on the positive side are polynomial expressions in \(1/y\) times the decaying exponential. Thus at \(y(0)=0\) the entire formal solution is \(y(t)=t\). Forward Euler also gives increment \(h\). Nevertheless the actual solution has strictly greater increment for every positive time.

Take \(r=1/4,N=4,M=12\). The retained polynomial is \(p(\theta)=r\theta\), and the degree-\(M\) slope polynomial is the constant one. On \(0<\theta\le1\),
\[
 \psi(r\theta)\le e^{-16}\theta^{13}.
\]
Indeed, the logarithm of their ratio, apart from the constant \(16\), is \(-16/\theta^2-13\log\theta\), with positive derivative on this interval. Thus (10) holds with \(V=e^{-16}/56\).

On the real state interval \([-1/2,1/2]\), the derivative of \(\psi\) is bounded by \(16e^{-4}<1/3\). For positive \(y\le1/2\), its derivative \(2y^{-3}e^{-1/y^2}\) is increasing, proving the stated bound; the exponential series through degree six gives \(e^4>48\). With \(L_U=1/3\), equation (11) holds for
\[
 U=\frac{72}{71}\,\frac{e^{-16}}{56}<\frac14.
\]
The bound on \(U\) verifies that the state tube lies inside the stated interval. The exact real local error of forward Euler at \(r\) therefore satisfies
\[
 \frac{e^{-64}}8\le y(1/4)-\frac14
       \le\frac{72e^{-16}}{71\cdot56}.
\]
The positive lower bound follows from \(y(t)\ge t\) and monotonicity of \(\psi\), integrating over \(t\in[1/8,1/4]\). Every formal Taylor coefficient of the local error would be zero. A purely point-jet analytic argument would be inapplicable to this nonanalytic field; the real weighted residual certificate is valid since it uses information on the actual path. This is only a mathematical regression, not an additional application in the empirical census.
