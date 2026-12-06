# Finite-step nonlinear minimax in the normalized analytic jet class

This section extends the preceding *principal-term* minimax theorem to genuine finite steps. It also identifies what a relative error can mean independently of the origin of state coordinates. No universal empirical ranking is claimed.

## 1. A natural analytic class and its full B-series

Translate the starting state to zero and normalize speed and length so that
\[
\|f(0)\|=1,\qquad \|D^k f(0)\|\le1\quad(k\ge1).
\tag{1}
\]
The norms of derivative tensors are induced multilinear operator norms. Require the field to equal its Taylor series about zero throughout the space. Equivalently, choose any sequence of symmetric real multilinear maps \(T_k\), \(\|T_0\|=1,\|T_k\|\le1\), and set \(f(x)=\sum_{k\ge0}T_k(x,\ldots,x)/k!\). This defines an entire real-analytic field; its derivatives at zero are exactly \(T_k\). The derivative constraints are pointwise full analytic-jet constraints, not uniform derivative bounds everywhere.

Let \(t=[t_1,\ldots,t_m]\) be a rooted tree with child multiset. Its elementary differential is \(F_t(0)=T_m(F_{t_1}(0),\ldots,F_{t_m}(0))\), with \(F_\bullet=T_0\). Then \(\|F_t(0)\|\le1\) by induction. Its symmetry factor is the product of child symmetry factors times factorials of child multiplicities; \(t!=|t|\prod_jt_j!\).

Write \(a_n=\sum_{|t|=n}1/(t!\sigma(t))\). The rooted multiset construction gives the formal identity
\[
a'(h)=\exp(a(h)),\qquad a(0)=0,\qquad
a(h)=\sum_{n\ge1} a_n h^n=-\log(1-h).
\tag{2}
\]
Indeed differentiating the coefficient of a tree cancels the root factor |t| in its factorial. Expanding exp(a) orders the children in all m! ways and divides by m!, leaving precisely the reciprocal child-multiplicity factorials. Hence \(a_n=1/n\). The full exact-flow B-series converges absolutely in norm for |h|<1:
\[
\varphi_h(0)=\sum_t\frac{h^{|t|}}{t!\sigma(t)}F_t(0),
\qquad
\sum_t\frac{|h|^{|t|}}{t!\sigma(t)}\|F_t(0)\|\le-\log(1-|h|).
\tag{3}
\]
The convergent derivative series is majorized by 1/(1-|h|) on compact subintervals. The Taylor series of f can be substituted absolutely because \|f(x)\|\le exp(\|x\|). By the same child multiset expansion its formal coefficients are the ODE right-hand side, so termwise differentiation solves the ODE. Local uniqueness then identifies (3) with the actual flow throughout |h|<1.

For an explicit RK tableau, define the nonnegative comparison stages for real r≥0 by
\[
X_i(r)=r\sum_{j<i}|a_{ij}|\exp(X_j(r)),\qquad
U(r)=r\sum_i|b_i|\exp(X_i(r)).
\tag{4}
\]
These are finite nested exponentials. Their power series converge everywhere and have nonnegative coefficients. Expanding by stages gives
\[
U(r)=\sum_t\frac{r^{|t|}}{\sigma(t)}
|\mathbf b|^T\boldsymbol\Phi_t(|A|).
\tag{5}
\]
More explicitly, for the original tableau the i-th stage derivative is
\(\sum_t h^{|t|-1}\Phi_t(A)_iF_t(0)/\sigma(t)\). This follows by induction on stages: a child contributes \(h A\Phi_{t_j}\) in the stage state, and Taylor expansion of T_m/m! supplies exactly the multiplicity factorial at the root. Componentwise \(|\Phi_t(A)|\le\Phi_t(|A|)\), so all expansions are absolutely dominated by (4)–(5). Therefore the actual RK increment is
\[
\Psi_h(0)=\sum_t\frac{h^{|t|}}{\sigma(t)}\mathbf b^T\boldsymbol\Phi_t(A)F_t(0).
\tag{6}
\]
Here \(\Psi_h(0)\) is the new state from zero.

For fixed 0<ρ<1, define the full conventional absolute coefficient sum
\[
\mathcal E(\rho)\coloneqq
\sum_t\frac{\rho^{|t|}}{\sigma(t)}
\left|\mathbf b^T\!\boldsymbol\Phi_t(A)-\frac1{t!}\right|.
\tag{7}
\]
It converges absolutely, bounded by \(U(\rho)-\log(1-\rho)\). For every field (1), \(\|\Psi_\rho(0)-\varphi_\rho(0)\|\le\mathcal E(\rho)\) by (3),(6). A uniform tail after grade N, for any ρ<r<1, is at most
\[
T_N\coloneqq(\rho/r)^{N+1}\big(U(r)-\log(1-r)\big).
\tag{8}
\]
This follows by nonnegative coefficient matching, then bounding each \((\rho/r)^n\) by \((\rho/r)^{N+1}\). The exact-flow tail alone is at most \(\rho^{N+1}/((N+1)(1-\rho))\). Thus the tail is uniform in dimension and all allowed jets, not an assumption about a particular polynomial field.

## 2. Exact all-normed-space finite-step supremum

The upper bound (7) is sharp over every finite-dimensional real normed space (dimension and norm unrestricted). For each N, use an \(\ell^1\) space with coordinate vectors \(\mathbf e_t\) for all trees of order ≤N. Define symmetric multilinear maps on basis tuples by
\[
T_k(\mathbf e_{t_1},\ldots,\mathbf e_{t_k})=
\begin{cases}
\mathbf e_{[t_1,\ldots,t_k]}&1+\sum|t_i|\le N,\\
0&\text{otherwise};
\end{cases}
\qquad T_0=\mathbf e_\bullet.
\tag{9}
\]
Each induced norm is at most 1: expand arbitrary input vectors in this basis, apply the triangle inequality, and use the product of input \ell^1 norms. For k≥N all maps vanish. The resulting Taylor polynomial field is admissible. By tree recursion every \(F_t=\mathbf e_t\) for |t|≤N, and every larger tree vanishes (either a child is too large or the root output grade exceeds N). Thus its actual full B-series truncate; no hidden higher terms, since (3),(6) are proven for this entire field. Its error norm is precisely the partial sum of (7) through N, one independent coordinate per tree with the *conventional* coefficient including symmetry factor. Monotone convergence of these finite partial sums proves
\[
\sup_{E,f}\|\Psi_\rho(0)-\varphi_\rho(0)\|=\mathcal E(\rho).
\tag{10}
\]
The supremum need not be attained in one finite dimension. No uniformity assumption on the lower sequence of examples is required beyond the already established absolute convergence. These are mathematical calibration fields, not independent ODE applications.

Restoring original derivative scale \(m_k=F/L^k\), \(F=\|f(y_0)\|>0,L>0\), every tree of order n contributes common factor \(F^n/L^{n-1}\). The dimensionless radius is \(\rho=hF/L\); divide error by L to obtain (7), or by initial displacement scale hF to obtain \(\mathcal E(\rho)/\rho\). For a polynomial field the largest admissible L is \(\min_{k\ge1,D^kf\ne0}(F/\|D^k f\|)^{1/k}\); higher derivatives vanish.

## 3. Two necessary limitations

Relative-to-absolute-state error, \(\|\Psi_h(y)-\varphi_h(y)\|/\|\varphi_h(y)\|\), cannot have a finite translation-invariant nonlinear envelope: for every h>0 a finite explicit stability polynomial R differs from exp at some λh with 0<|λ|≤1. The scalar affine field f(x)=1+λx at start zero obeys (1) and has nonzero one-step error \((R(\lambda h)-e^{\lambda h})/\lambda\). Translate the field and start by \(-\varphi_h(0)+\varepsilon\). RK and exact flow commute with translation; the numerator and all normalized initial derivatives stay fixed, while the exact endpoint becomes ε. The ratio is unbounded as ε→0. This is why the homogeneous linear exact-flow-relative state norm is not an origin-free nonlinear measure.

Pointwise smooth derivative constraints without analyticity or a uniform neighborhood bound do not provide a finite-step absolute envelope at all, even if *every* initial derivative is bounded. On the scalar constant field 1, an explicit tableau has finitely many stage locations \(c_i h\) and a fixed output. Choose a smooth positive field equal to 1 on tiny neighborhoods of zero and each stage location, and equal to a huge positive constant H elsewhere along a sufficiently long interval [0,M]. The total lengths of those neighborhoods can be <h/2, so the travel time from 0 to M is ≤h/2+M/H<h for sufficient H. Construct f via finitely many smooth bump cutouts, 1≤f≤H everywhere, so the exact solution exists. All initial derivatives except f(0)=1 vanish; induction preserves every RK stage evaluated slope=1 and hence its original output. The actual endpoint exceeds M, arbitrary. The analytic hypothesis in (1), or appropriately uniform derivative control, is indispensable for finite steps.

## 4. Relative to exact displacement: a finite translation-invariant bracket

Use \(\|\varphi_\rho(0)\|\) as denominator after translating the start to zero. It is the norm of the true flow increment, independent of choice of origin. The analytic class ensures this denominator is uniformly separated from zero for 0<ρ<1.

**Chord bound.** Set s(t)=\|y(t)\| along the exact flow y(t), d=s(ρ). Since \|f(y)\|≤e^{s}, s is absolutely continuous and \(|(e^{-s})'|\le1\) almost everywhere. Consequently
\(e^{-s(t)}\ge\max(1-t,e^{-d}-\rho+t)\), including e^{-d}≥1−ρ. The two affine lower bounds cross at \(t_*=(1-e^{-d}+\rho)/2\in[0,\rho]\), with common value \(m=(1+e^{-d}-\rho)/2>0\). Integrating their reciprocals gives
\[
\int_0^\rho e^{s(t)}dt\le -d-2\log m.
\tag{11}
\]
Take a supporting functional \(\ell\) of norm 1 with \(\ell(f(0))=1\) (Hahn–Banach). From the Taylor bound \(\|f(y)-f(0)\|\le e^{s}-1\), we obtain \(\ell(f(y))\ge2-e^{s}\). Hence
\(d\ge\ell(y(\rho))\ge2\rho+d+2\log m\).
It follows that m≤e^{-ρ}, i.e.
\[
D_-(\rho)\coloneqq-\log(\rho-1+2e^{-\rho})
\ \le\ \|\varphi_\rho(0)\|\ \le\
D_+(\rho)\coloneqq-\log(1-\rho).
\tag{12}
\]
Here \(0<\rho-1+2e^{-\rho}<1\) on (0,1): its minimum is log 2, and e^{-ρ}<1−ρ/2 for 0<ρ<1. Positivity thus holds for the whole guaranteed flow radius, not merely sufficiently small h. The upper bound is sharp by scalar f(x)=e^x. This does not assert sharpness of the lower bound.

Let \(\mathcal R(\rho)\) be the supremum of error divided by the exact displacement in this class. From (10),(12),
\[
\frac{\mathcal E(\rho)}{D_+(\rho)}
\le \mathcal R(\rho)\le
\frac{\mathcal E(\rho)}{D_-(\rho)}.
\tag{13}
\]
For the lower inequality take the normed-space sequence (9): its exact increment has \ell^1 norm \(\sum_{n\le N}\rho^n/n\), so its ratios converge to the lower endpoint. The upper follows for every field. The same bracket works if the exact numerator supremum is taken over only Euclidean spaces, replacing the numerator by that supremum. Both D_±/ρ→1. In particular for an order-p method, \(\mathcal R(\rho)/\rho^p\) tends the corresponding sharp principal minimax constant, conventional L1 if all norms allowed, generally different in Euclidean norm. The latter distinction is established by earlier exact signed-profile counterexamples; no claim that (7) is sharp Euclidean.

## 5. Euclidean finite-dimensional convergent hierarchy

Truncate the error and exact-flow expressions through grade N; let E_N be the sharp Euclidean norm supremum of the truncated error over admissible jets through N−1. Any field's elementary differentials of orders ≤N span a space of dimension ≤ total number of trees through N. Restrict the input of each tensor to that span and orthogonally project its output back to the span. The induced norm cannot increase, and by tree induction every elementary differential through N is exactly unchanged. Pad to the fixed dimension bound; the space of such finite normalized jets is compact, so the maximum exists. All these finite jets can be realized by their Taylor polynomial with higher derivatives zero, in the stated analytic class. The uniform tail (8) then gives
\(|E_N-E_{\mathrm{full,Euclidean}}|\le T_N\).
This is a convergent semialgebraic optimization hierarchy at rational ρ and rational tableau: the multilinear norm constraints are definable by quantified real polynomial inequalities; the finite objective squared is a polynomial. For algebraic coefficients the same holds over their real algebraic field. Computational size is substantial.

For the relative displacement ratio, let a,b be actual numerator/denominator norms, and a_N,b_N their truncations. Uniform bounds \(|a-a_N|\le T_N\), \(|b-b_N|\le V_N=\rho^{N+1}/((N+1)(1-\rho))\). Once \(V_N<D_-\), every admissible finite jet (realize as polynomial) has \(b_N\ge D_--V_N>0\). For B any upper bound on all a_N (e.g. U(ρ)−log(1−ρ)), 
\[
\left|\frac a b-\frac{a_N}{b_N}\right|
\le \frac{T_N}{D_-}+\frac{B V_N}{D_-(D_--V_N)}.
\tag{14}
\]
The same simultaneous span restriction preserves numerator and denominator, so finite compact semialgebraic ratio maxima converge uniformly to the exact Euclidean relative envelope. This is an exact characterization with explicit tail error, not an asserted inexpensive practical scalar.

## 6. Affine exact-displacement-relative special case

For affine f(y)=Jy+v with start zero and \|v\|=1, let Z=hJ. The exact increment is \(h\phi_1(Z)v\), with \(\phi_1(z)=(e^z-1)/z\), and RK increment is \(h\psi_R(Z)v\), with \(\psi_R(z)=(R(z)-1)/z\). These removable-at-zero functions follow immediately from the chain recurrence (only unary trees survive) or affine augmentation. If \(\|Z\|_2\le\rho<2\pi\), \(\phi_1\) has no zeros in that disk, so its matrix evaluation is invertible. The exact relative-to-displacement operator supremum is
\[
\max_{|z|\le\rho}\left|\frac{R(z)-e^z}{e^z-1}\right|,
\tag{15}
\]
the quotient analytically continued at zero. The disk calculus (finite unitary dilation in the earlier linear envelope packet) applies by polynomial approximation inside the pole-free disk; real 2×2 complex-scalar realization attains the scalar maximum. The initial slope's unit-norm constraint does not change the supremum of a homogeneous ratio. At small radius, if l is linear order, (15)/ρ^l tends the first nonzero chain coefficient magnitude. Unlike relative-to-state norm this is translation invariant. At or beyond 2π the exact flow of a rotation can return to its starting point (zero denominator); there is no unrestricted finite quotient claim. This is a natural special case of the displacement normalization in (13), independent of the arbitrary origin of state coordinates.
