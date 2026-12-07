# Exact stability margins under coefficient conversion

Status: independently audited written proofs and exact arithmetic replay (PASS), not native Lean. This concerns mathematical stability of stored coefficients, not execution roundoff, and complements the prior observed frozen-mode failure in STORAGE-STABILITY.md. No new aggregate score or claim of universally good application rankings.

## 1. Exact finite-box stability

For a real ERK tableau define \(R(z)=1+z b^T(I-zA)^{-1}\mathbf1\). Use independent relative perturbations \(x\mapsto x(1+\varepsilon\theta_x)\) of every nonzero tableau coefficient \(x\) (strict entries of \(A\) and entries of \(b\)), with \(-1\le\theta_x\le1\), \(0<\varepsilon<1\). Zero entries remain zero. Denote the perturbed polynomial by \(R_{\varepsilon,\theta}\), and define
\[
S_\varepsilon=\{z:\ \max_\theta |R_{\varepsilon,\theta}(z)|\le1\}. \tag{1}
\]
The nominal set is \(S_0\). This is a worst-case stability guarantee for an explicitly specified box, not a model for the distribution of actual RNE errors.

Every monomial in the ERK stability polynomial is one output weight times the product of edges along a simple strictly decreasing path. Each variable occurs at most once. Thus \(R_{\varepsilon,\theta}(z)\) is multi-affine in the relative multipliers. Its values throughout the box lie in the convex hull of the values at its \(2^d\) corners, where \(d\) is the number of perturbed nonzero entries; multilinear interpolation gives the convex combination. Consequently (1) is **exactly** the intersection of the corner stability regions. At real or complex \(z\), the maximum modulus is attained at a corner. This is also true for strict-entry/output perturbations of a DIRK with fixed diagonal, at any \(z\) where its diagonal denominator is nonzero, since the triangular path resolvent with fixed denominators has the same multi-affinity. No complex corner claim is made for variable implicit diagonals.

For each subset \(U\) of distinct active coefficients, put \(D_U R=(\prod_{x\in U}x)\partial_U R\). Independent equiprobable corner signs give the exact second-moment identity
\[
\mathbb E_{\theta=\pm1}|R_{\varepsilon,\theta}(z)|^2
=|R(z)|^2+\sum_{U\ne\varnothing}\varepsilon^{2|U|}|D_U R(z)|^2. \tag{2}
\]
This follows by expanding about the central coefficients and orthogonality of the sign products. In particular the right side is a necessary margin test for robust stability; it is not in general sufficient. For any \(z\ne0\) and \(b\ne0\), the multi-affine polynomial in the *uncentered* multipliers is nonconstant (the singleton monomial for any nonzero \(b_i\) has coefficient \(z b_i\)). Hence some \(D_U R(z)\ne0\). Every nonzero nominal boundary point \(|R(z)|=1\) is excluded from \(S_\varepsilon\) for every \(\varepsilon>0\). The point zero is always stable.

The exponential sum in (2) also has a polynomial-time positive recursion. Put \(L=(I-zA)^{-1},\ P=L\mathbf1,\ Q=b^TL\). Let \(\widehat P\) be the random perturbed forward stages, with independent corner signs. Write the row innovation
\[
\xi_i=z\varepsilon\sum_{j<i}a_{ij}\theta_{ij}\widehat P_j.
\]
Conditional on previous rows it has mean zero; different row innovations are uncorrelated. The path recursion gives \(\widehat P-P=L\xi\), since \(P=\mathbf1+zAP\). Define \(v_i=\mathbb E|\xi_i|^2,\ m_i=\mathbb E|\widehat P_i|^2\). The exact forward recursions are
\[
v_i=\varepsilon^2|z|^2\sum_{j<i}a_{ij}^2m_j,\qquad
m_i=|P_i|^2+\sum_{j\le i}|L_{ij}|^2v_j.
\]
The independent output-weight innovation, conditional on all stages, also has mean zero. Therefore
\[
\mathbb E|\widehat R|^2
=|R|^2+|z|^2\sum_i|Q_i|^2v_i+
          \varepsilon^2|z|^2\sum_i b_i^2m_i. \tag{2a}
\]
Computing \(L\) by triangular solves and the nonnegative sums costs \(O(s^3)\) operations, no corner enumeration. The proof needs only independent mean-zero multiplier deviations of common variance \(\varepsilon^2\), not Gaussianity. For the actual corner distribution, (2a) is exactly (2) and supplies an efficient *necessary* robust margin. Neither the expectation nor the independent-noise model is a deterministic RNE prediction.

For a consistent ERK, \(R\) is a nonconstant polynomial, so \(S_0\) is compact. The nested \(S_\varepsilon\subseteq S_0\) converge to \(S_0\) in Hausdorff distance as \(\varepsilon\downarrow0\). Every strictly stable point eventually belongs to all smaller boxes by continuity; every boundary point is approached by strictly stable points by the open mapping theorem. Compactness gives the uniform Hausdorff conclusion. Nevertheless, individual reach measures need not converge, as shown below. For actual rounded polynomials with vanishing nominal highest-degree coefficient, distant new components could arise; the Hausdorff assertion here is specifically for the nested robust sets.

We will also use the signed relative first derivatives. Writing \(P=(I-zA)^{-1}\mathbf1,\ Q=b^T(I-zA)^{-1}\), they are
\[
D_{b_i}R=b_i zP_i,\qquad D_{a_{ij}}R=a_{ij}z^2 Q_iP_j,\qquad
K(z)=\sum_x|\operatorname{Re}(\overline R D_xR)|. \tag{3}
\]
On each compact set, uniformly as \(\varepsilon\downarrow0\),
\[
\max_\theta(|R_{\varepsilon,\theta}(z)|^2-1)=|R(z)|^2-1+2\varepsilon K(z)+O(\varepsilon^2). \tag{4}
\]
Indeed every corner Taylor remainder is uniformly \(O(\varepsilon^2)\), and the linear maximum chooses individual signs. At real nonzero \(z\) with \(|R(z)|=1\), \(K(z)>0\): take the latest nonzero output \(b_i\). Then \(Q_i=b_i\) and
\[
D_{b_i}R-\sum_{j<i}D_{a_{ij}}R=z b_i\ne0.
\]
This uses only the explicit stage recursion. For a complex point the radial projection in (3), rather than \(\sum |D_xR|\), is the relevant support function.

## 2. The two exact reaches that collapse

By reach we mean the largest radius of an entire contained segment or disk, starting at the origin, as in the existing four stability measures. In particular a detached stable imaginary interval does not count as imaginary-axis reach.

For *any* real RK of order at least two, \(R(z)=1+z+z^2/2+O(z^3)\) near zero. Uniformly scaling only the output weights by \(\lambda>1\) gives \(R_\lambda=1+\lambda(R-1)\), with
\[
|R_\lambda(iy)|^2-1=\lambda(|R(iy)|^2-1)+\lambda(\lambda-1)|R(iy)-1|^2
=\lambda(\lambda-1)y^2+O(y^4). \tag{5}
\]
Thus the robust imaginary reach and robust left-half-disk radius are identically **zero for every positive relative box radius**, even for a nominally A-stable method. This is a local analytic assertion, valid also for implicit RK. Independent RNE need not realize the adverse direction, but can do so exactly (Section 5). Enforcing only exact consistency is insufficient: keeping \(b\) fixed and scaling \(A\) down by \(1-\varepsilon\) leaves \(R'(0)=1\) but changes its quadratic coefficient to \((1-\varepsilon)/2\), producing the positive curvature \(\varepsilon y^2\).

The actual size of the near-origin loss is more informative than the zero reach. Suppose the nominal polynomial has positive imaginary reach, and write its first nonzero imaginary defect
\[
|R(iy)|^2-1=-a y^{2m}+O(y^{2m+2}),\qquad a>0,\quad m\ge2. \tag{6}
\]
For an order-\(\ge2\) ERK, the coefficient of \(y^2\) after perturbation is \(\beta_1^2-2\beta_2\), where \(\beta_1=b^T\mathbf1,\beta_2=b^TA\mathbf1\). Its relative derivative has output entries \(2b_i(1-c_i)\) and stage entries \(-2b_i a_{ij}\). Define
\[
G=2\sum_i |b_i(1-c_i)|+2\sum_{i>j}|b_i a_{ij}|\ \ge2. \tag{7}
\]
The inequality uses the two paid moments, each signed sum in (7) before its absolute value being \(1/2\). Equality holds for nonnegative \(A,b\) with \(c_i\le1\). For all sufficiently small \(y,\varepsilon\), the exact robust squared-modulus excess has the uniform expansion
\[
M_\varepsilon(y)=\max_\theta(|R_{\varepsilon,\theta}(iy)|^2-1)
=G\varepsilon y^2-a y^{2m}
 +O(\varepsilon^2y^2+\varepsilon y^4+y^{2m+2}). \tag{8}
\]
The coefficients of every higher even power are continuous polynomials of the perturbed entries; the first-order maximum of the \(y^2\)-coefficient is attained by its signed derivative direction, and all other errors have the stated uniform size.

Let \(y_\varepsilon=\inf\{y>0:iy\in S_\varepsilon\}\) be the first *return* to robust stability. For sufficiently small \(\varepsilon\) this is positive and finite, and
\[
y_\varepsilon\sim (G\varepsilon/a)^{1/(2m-2)}. \tag{9}
\]
Indeed divide (8) by \(y^2\); it is strictly positive for \(0<y\le(1-\xi)(G\varepsilon/a)^{1/(2m-2)}\) and negative at \(y=(1+\xi)(G\varepsilon/a)^{1/(2m-2)}\), for every fixed \(0<\xi<1\) and all small enough \(\varepsilon\). The peak excessive one-step amplification in the lost initial interval satisfies
\[
\max_{0\le y\le y_\varepsilon}\bigl(\max_\theta |R_{\varepsilon,\theta}(iy)|-1\bigr)
\sim \frac{m-1}{2m^{m/(m-1)}}(G\varepsilon)^{m/(m-1)}a^{-1/(m-1)}. \tag{10}
\]
Rescale \(y=(G\varepsilon/a)^{1/(2m-2)}v\) in (8). The normalized squared excess converges uniformly on bounded \(v\) to \(v^2-v^{2m}\); its maximum on \([0,1]\) occurs at \(v=m^{-1/(2m-2)}\). Division by the sum of the moduli with one gives the factor \(1/2\). Uniform scaling of \(b\) by \(1+\eta\) alone has the same laws with \(G\varepsilon\) replaced by \(\eta\), directly from (5). These are sharp power laws for the local gap, not assertions about a global ODE solve. In particular loss of exact reach can coexist with very small growth per step.

For a nearby family of real stable polynomials (or rational functions analytic jointly near zero), \(\partial_x |R(x+iy)|^2>0\) in a uniform small neighborhood if \(\beta_1\) remains bounded away from zero. Hence a positive uniform imaginary reach implies a positive uniform left-half-disk radius: move horizontally from \(iy\) to \(x+iy\) with \(x\le0\). For example if the first \(2m-2\) Taylor coefficients of the stability polynomial are kept exactly fixed at the nominal values in (6), and all later coefficients vary in a sufficiently small neighborhood, the lower even defects remain zero and the leading negative one persists uniformly. Both reaches are then positive. This is a sufficient repair condition, not a necessary one (one may also allow stabilizing lower even defects).

## 3. Real-axis first contact and genuine continuous tangent margin

### 3.1 Negative real-axis reach

Let \(r_c\) be the first positive \(x\) with \(|R(-x)|=1\) for a consistent ERK. It exists, is positive and finite. Heuristically the nominal segment may pass through a tangential boundary contact, whereas any adverse box must stop before that contact. In fact its robust negative reach \(r_-(\varepsilon)\) is strictly below \(r_c\) and converges to \(r_c\) as \(\varepsilon\downarrow0\). The upper follows from Section 1; the lower from uniform strict stability on compact subintervals of \(0<x<r_c\), and a uniform small initial negative interval since \(R'_{\varepsilon,\theta}(0)\) is positive for small boxes.

There is an exact leading law even for tangencies. If, as \(t\downarrow0\),
\[
|R(-(r_c-t))|^2-1=-a_c t^k+O(t^{k+1}),\quad a_c>0,
\]
with \(k\ge1\) the finite contact multiplicity, then
\[
r_-(\varepsilon)=r_c-
 \left(\frac{2K(-r_c)}{a_c}\right)^{1/k}\varepsilon^{1/k}
 +o(\varepsilon^{1/k}). \tag{11}
\]
Use (4) and \(K(-r_c)>0\). For fixed small relative tolerance \(\xi\), the robust excess is positive at \(t=(1-\xi)(2K/a_c)^{1/k}\varepsilon^{1/k}\), negative throughout \( (1+\xi)(2K/a_c)^{1/k}\varepsilon^{1/k}\le t\le t_0\) for sufficiently small fixed \(t_0\), and strictly negative on the remaining fixed interior interval. The uniform origin argument above covers \(x\) near zero. This proves the first-contact law without assuming the perturbed envelope has a unique root. For a simple contact it is the usual derivative formula \(r_c-\varepsilon K(-r_c)/|R'(-r_c)|+o(\varepsilon)\). If the first contact is tangential and followed by another stable interval, \(r_c\) can be strictly smaller than the nominal reach.

Example: the four-stage unit-subdiagonal strict shift with \(b=(1/2,5/2,-1/2,-3/2)^T\) is order two, and
\[
R(-x)=1-x(1-x)^2(1+3x/2).
\]
It is strictly stable for \(0<x<1\), touches \(+1\) at \(x=1\), stays stable just beyond, and the nominal reach is the unique \(x>1\) satisfying \(x(1-x)^2(1+3x/2)=2\), lying in \((3/2,2)\). Strict stability before 1 follows from \(x(1-x)\le1/4\) and the other factors, giving a positive subtracted quantity less than 1. After 1 that quantity is strictly increasing to infinity. Here \(a_c=5,\ k=2,\ K(-1)=4\), so the robust reach tends to 1 with deficit \(\sqrt{8/5}\sqrt\varepsilon+o(\sqrt\varepsilon)\), rather than to the nominal reach.

### 3.2 Tangent-disk radius with an exact derivative (all consistent ERK)

Write \(D=\{w:|w+1|\le1\}\), and \(r_T(\varepsilon)=\sup\{r:rD\subseteq S_\varepsilon\}\). For every consistent ERK, put \(r_0=r_T(0)>0\); it is finite by compactness. We can treat the ever-active origin without a special limiting-direction choice by normalizing the boundary.

On the circle \(w\in\partial D\), set \(u=|w|^2\in[0,4]\). We have \(w+\overline w=-u,\ w\overline w=u\). Since \(R\) has real coefficients, \(R(rw)R(r\overline w)-1\) is a symmetric polynomial in \(w,\overline w\) with zero constant. After substituting these two elementary symmetric functions, it is a polynomial in \(u\) divisible by \(u\). Define the polynomial
\[
F(r,u)=\frac{|R(rw)|^2-1}{u}\quad(u>0),\qquad
F(r,0)=-r\beta_1+r^2(\beta_1^2-2\beta_2), \tag{12a}
\]
where \(\beta_1,\beta_2\) are the first two stability coefficients (take a missing coefficient to be zero). The value at zero follows by the quadratic expansion. All coefficients of \(F\) are polynomial in the tableau and \(r\); this applies identically to the perturbed polynomial \(F_{\varepsilon,\theta}\). An explicit evaluation uses \(L_0=2,L_1=-u,L_j=-uL_{j-1}-uL_{j-2}\), since \(L_j=w^j+\bar w^j\). For \(R(z)=\sum_i\beta_i z^i\), expand the numerator as \(\sum_i\beta_i^2r^{2i}u^i+\sum_{i>j}\beta_i\beta_j r^{i+j}u^j L_{i-j}-1\), then divide by \(u\).

By the maximum modulus principle, \(rD\) is stable exactly when \(F(r,u)\le0\) for all \(u\in[0,4]\). The added endpoint zero is equivalent by continuity. For rational/algebraic tableau entries and box radius, this is an exact univariate polynomial sign test (one polynomial per corner), not an angular sampling approximation; polynomial real-root isolation or real quantifier elimination can certify a candidate radius. For small \(r>0\), \(F(r,u)=-r\beta_1+O(r^2)\) uniformly; since \(\beta_1\) remains positive for small boxes this proves positive small robust tangent disks. For \(0<r<r_0\), the nonzero circle points lie strictly inside \(r_0D\) and so have strict nominal stability by the maximum modulus principle. At \(u=0\), \(F(r_0,0)\le0\) implies \(r_0(\beta_1^2-2\beta_2)\le\beta_1\); it follows that \(F(r,0)<0\) for every smaller positive \(r\). Thus \(F(r,\cdot)\) has a uniform strict margin on the compact interval. By continuity \(r_T(\varepsilon)\to r_0\). The same conclusion holds for any nonempty families of coefficients tending uniformly to the nominal ones. Uniform scaling of all \(A,b\) by \(1+\varepsilon\) is one allowed corner and gives \(R((1+\varepsilon)z)\), so \(r_T(\varepsilon)\le r_0/(1+\varepsilon)\).

Let \(\mathcal B=\{u\in[0,4]:F(r_0,u)=0\}\), compact and nonempty (otherwise a larger radius would be stable by continuity). Every active point has \(F_r(r_0,u)>0\). At \(u=0\) this is immediate: the active equality forces \(r_0(\beta_1^2-2\beta_2)=\beta_1\), hence \(F_r(r_0,0)=\beta_1>0\). At \(u>0\), write \(w+1=\xi\) on the unit circle. The nonconstant holomorphic disk map \(f(\zeta)=R(r_0(\zeta-1))\) has strictly positive outward derivative of its squared modulus at an active point: apply the Schwarz lemma after the automorphism sending \(f(0)\) to zero to obtain
\(1-|f(\rho\xi)|^2\ge(1-\rho^2)(1-|f(0)|)^2/(1-|f(0)|^2)\).
Let \(\rho\uparrow1\). The tangential derivative is zero at that maximum. The outward normal is parallel to \(w+1\), and \(\operatorname{Re}(w\overline{w+1})=1-\operatorname{Re}(w+1)>0\) for \(w\ne0\). This proves \(F_r=2\operatorname{Re}(\overline{R(r_0w)}R'(r_0w)w)/u>0\).

The exact first-order box loss is
\[
\boxed{r_T(\varepsilon)=r_0-\varepsilon
   \max_{u\in\mathcal B}\frac{\sum_x|D_x F(r_0,u)|}{F_r(r_0,u)}
   +o(\varepsilon).} \tag{12}
\]
Here \(D_x=x\partial_x\) refers to the relative tableau derivative. For the proof write \(J(u)=\sum_x|D_x F(r_0,u)|\) and let the maximal ratio be \(L\). The polynomial formulation makes the first-order box maximum \(F+ \varepsilon J+O(\varepsilon^2)\) uniform even at \(u=0\). At the candidate radius \(r_0-\varepsilon(L+\xi)\), the derivative of this normalized excess at every nominal active point is \(J-(L+\xi)F_r<0\), uniformly on the compact active set. Uniform Taylor expansion in radius and box signs yields strict stability in its fixed neighborhood, since the nominal excess is nonpositive. The compact complement has a strict margin. Thus this radius is feasible. At a maximizing active point, radius \(r_0-\varepsilon(L-\xi)\) gives positive normalized excess, so it is infeasible, and all larger radii are infeasible by nested disks. Let \(\xi\downarrow0\). Uniform scaling gives \(\sum_xD_x F=r_0 F_r\) at the evaluated radius, so \(L\ge r_0\). No unique point of contact or strict concavity assumption is required.

For order at least two, \(\beta_1=1,\beta_2=1/2\), so \(F(r_0,0)=-r_0<0\) and only nonzero active points enter. At these points the ratio in (12) simplifies to
\[
\frac{K(r_0w)}{\operatorname{Re}(\overline{R(r_0w)}R'(r_0w)w)}
\]
using (3); thus the exact derivative is the support of the signed relative coefficient changes projected onto the outward direction, divided by nominal radial growth. At order one the normalized origin itself can be the *only* active point. For example the order-one ERK \(a_{21}=1,\ b=(3/2,-1/2)^T\) has \(R(z)=1+z-z^2/2\), \(r_0=1/2\). Here
\(F(r,u)=-r+2r^2-(r^2/2)(1-r-r^2/2)u\);
at \(r_0\) its sole zero is \(u=0\), and the \(u=0\) derivative formula gives \(r_T(\varepsilon)=1/2-\varepsilon/2+o(\varepsilon)\). This is why excluding the normalized origin without the order-two guard would be incorrect.

## 4. Closed examples at a fixed nominal stability polynomial

### 4.1 Every real two-stage order-two ERK

Such a tableau has \(a_{21}=a\ne0,\ b_2=1/(2a), b_1=1-b_2\), and nominal \(R(z)=1+z+z^2/2\). Its tangent radius is one since \(R(-1+w)=(1+w^2)/2\), and negative reach two. Let the three multipliers on \(b_1,b_2,a\) be \(u_1,u_2,v\in[1-\varepsilon,1+\varepsilon]\), ignoring a multiplier on a zero entry. Then \(\widehat R=1+\beta_1z+\beta_2z^2\), with \(\beta_1=b_1u_1+b_2u_2,\ 2\beta_2=u_2v>0\). If the minimum \(\beta_1\le0\), some corner is unstable on every sufficiently small negative real point, and both robust radii are zero. Otherwise the exact robust tangent radius is the minimum of \(\beta_1/(2\beta_2)\) over the box:
\[
r_T(\varepsilon)=
\begin{cases}
[1+\varepsilon(b_2-b_1)]_+/(1+\varepsilon)^2,& b_1\ge0,\\
[1+\varepsilon(b_1-b_2)]_+/(1-\varepsilon^2),& b_1<0,
\end{cases}
\qquad r_-(\varepsilon)=2r_T(\varepsilon). \tag{13}
\]
Here \([x]_+=\max(x,0)\). Minimize the ratio \((b_1u_1/u_2+b_2)/v\) directly; the stated positive-part formula also covers the nonpositive minimum. To prove sufficiency for the positive case, at \(z=r(w-1), |w|\le1\), the three coefficients of \(1+\beta_1z+\beta_2 z^2\) as a polynomial in \(w\) are \(1-\beta_1r+\beta_2r^2,\ r(\beta_1-2\beta_2 r),\ \beta_2r^2\). The last two are nonnegative at the ratio minimum. The first is nonnegative since \(r\max\beta_1\le1\): if both weights are nonnegative, \(\max\beta_1=1+\varepsilon\) and \(r\le1/(1+\varepsilon)\); if \(b_2<0\), write \(d=b_1-b_2>1\), so \(r\max\beta_1=(1-\varepsilon^2d^2)/(1+\varepsilon)^2\le1\); if \(b_1<0\), write \(d=b_2-b_1>1\), and the denominator is \(1-\varepsilon^2\), again at most one. Their sum is one, hence the disk is stable. Necessity follows on the negative axis for a minimizing corner, where any larger radius gives \(\widehat R(-2r)>1\). This proves both radii exactly.

Explicit midpoint has \(r_T=1/(1+\varepsilon)\), while Heun has \(r_T=1/(1+\varepsilon)^2\), despite identical nominal regions. A sufficiently cancellation-prone signed two-stage member has zero robust negative/tangent reach at every fixed positive \(\varepsilon\). The formula verifies the first derivatives in (11), (12), but shows that the nominal stability polynomial itself cannot determine robustness.

### 4.2 Exact fixed clocks and weights are still insufficient

For \(M\ge1\) define a four-stage ERK with \(b=(1/6,1/3,1/3,1/6)^T\) and strict rows
\[
a_{21}=1/2,\quad
(a_{31},a_{32})=(1/2-M,M),\quad
(a_{41},a_{42},a_{43})=(2M-1,\,2-2M-1/(2M),\,1/(2M)).
\]
Its clocks are \(c=(0,1/2,1/2,1)\), \(Ac=(0,0,M/2,1-M)\), and \(A^2c=(0,0,0,1/4)\). All four order-three conditions hold, but \(b^T CAc=1/6-M/12\ne1/8\), so exactly order three. Its stability polynomial is the classical order-four polynomial, independent of \(M\).

Even constrain perturbations to leave *all* output weights and row sums fixed exactly (thus order two remains exact). For fixed \(0<\varepsilon<1\) change only
\[
a_{31}'=a_{31}+\varepsilon(M-1/2),\qquad
a_{32}'=a_{32}-\varepsilon(M-1/2).
\]
This is a valid relative-box perturbation, and the cubic coefficient changes from \(1/6\) to \(1/6-\varepsilon(M-1/2)/6\); the quartic is \((1-\varepsilon(1-1/(2M)))/24\), bounded. At \(x=t/\sqrt M\),
\[
\sqrt M\,(\widehat R(-x)-1)\longrightarrow -t+\varepsilon t^3/6.
\]
For any fixed \(t>\sqrt{6/\varepsilon}\) the point is unstable for large \(M\). Thus the constrained robust negative reach and tangent radius tend to zero, although every nominal region is identical, every output is positive, every clock is in \([0,1]\), and the two lowest orders are preserved under the perturbation. Matching lower order in \(M\) holds for the whole constrained box: all its polynomials have coefficients \(1,1,1/2,\beta_3,\beta_4\) with \(|\beta_3|\le(1+\varepsilon)M/3,\ |\beta_4|\le(1+\varepsilon)^2/24\). For \(|z|\le2r\), \(z\in rD\), take \(r=1/(16\sqrt M)\). Then \(|\widehat R-1|\le2|z|\), and
\[
|\widehat R|^2-1\le-|z|^2/r+5|z|^2+(4M/3)|z|^3+|z|^4/3\le0.
\]
The last inequality follows from \(5r+8Mr^2/3+4r^3/3<1\). Hence the two constrained robust radii are \(\Theta(M^{-1/2})\) for each fixed box radius. This example concerns linear stability under coefficient perturbations, not large nonlinear sensitivities alone.

### 4.3 Implicit midpoint: exact robust region

The one-stage implicit midpoint method has \(a=1/2,b=1\) and nominal A-stability. For positive independently perturbed \(a',b'\),
\[
\widehat R(z)=\frac{1+(b'-a')z}{1-a'z},\qquad
|\widehat R(z)|\le1\ \Longleftrightarrow\
2\operatorname{Re}z+(b'-2a')|z|^2\le0.
\]
The denominator pole never satisfies that inequality. Maximizing \(b'-2a'\) over the box gives \(2\varepsilon\). Therefore the *entire* robust region is exactly the disk with center \(-1/(2\varepsilon)\) and radius \(1/(2\varepsilon)\). Its imaginary and half-disk reaches are zero; negative reach \(1/\varepsilon\) and tangent radius \(1/(2\varepsilon)\). The nominal region is the whole left half-plane. More generally every order-two-or-higher nominal A-stable method loses exact A-stability in the unrestricted box by (5), and every nominal L-stable method loses the exact limit \(R(\infty)=0\) under uniform rescaling of \(b\) by a factor other than one. These are fragilities of strict mathematical stability conditions, not a claim that ideal or actual binary implicit methods are unusable.

## 5. Actual binary coefficient conversion: classical RK4

This loss is not only a pessimistic independent-box phenomenon. Use ordinary binary round-to-nearest with \(q\) significant bits and no underflow/overflow. All classical RK4 strict entries are exactly representable. Its weights are \(1/6,1/3,1/3,1/6\); the power-of-two relation is respected by rounding. The rounded weights are exactly \(\lambda_q b\), where
\[
\lambda_q=1+(-1)^q 2^{-q-1}. \tag{14}
\]
Indeed the grid spacing at \(1/3\) is \(2^{-q-1}\), and \(2^{q+1}/3\) has fractional part \(2/3\) for even \(q\), \(1/3\) for odd \(q\). No midpoint tie occurs. The exact polynomial stored at that precision is therefore \(R_q=1+\lambda_q(R-1)\).

As the nominal \(R=1+z+z^2/2+z^3/6+z^4/24\) satisfies
\[
|R(iy)|^2-1=y^6(y^2-8)/576,
\]
its imaginary reach is \(2\sqrt2\), and its left-half-disk reach is positive by the horizontal derivative argument in Section 2. At every **even** precision \(q\), both stored reaches are exactly zero by (5). At every **odd** precision \(\lambda_q<1\), the stored \(R_q\) is the convex combination \((1-\lambda_q)1+\lambda_q R\), so the nominal region is contained in the stored region. The two odd subsequence reaches converge to their nominal positive values: any radius larger than the nominal has some fixed point of strict violation, and uniform convergence of the polynomial on bounded sets preserves that violation eventually. Thus these two exact measures do not even converge along the binary precision sequence, although the actual stored stability regions converge in Hausdorff distance. For the latter assertion the degrees and leading coefficient are uniformly nondegenerate, giving a common bounded region; uniform convergence excludes every compact nominal exterior neighborhood, and strict nominal interior points eventually lie in the stored sets.

At even \(q\), put \(\eta=\lambda_q-1=2^{-q-1}\). The initial imaginary-axis gap has width
\[
y_q\sim (72\eta)^{1/4},
\]
and peak magnitude excess \(2\sqrt{2/3}\,\eta^{3/2}+o(\eta^{3/2})\), by (9), (10) with output-only scaling \(a=1/72,m=3\). Indeed the exact excess divided by \(\lambda_q y^2\) is
\[
\eta(1-y^2/12)+\lambda_q y^4(y^2-8)/576.
\]
For binary32 (\(q=24\)), exact rational checks enclose the initial gap end between 0.03827 and 0.03829, while the peak one-step modulus excess is between \(8.39\cdot10^{-12}\) and \(8.42\cdot10^{-12}\). To certify the latter, put \(t=y^2\), \(E(t)=|R_q(iy)|^2-1\). From the displayed polynomial, \(E''(t)=\lambda_q[-\eta/6+\lambda_q t(t-4)/48]<0\) for \(0<t<4\). Its derivative changes sign in [0.0008456,0.0008459], and the maximum is bounded below by the interior sample at 0.0008457 and above by the left endpoint tangent at the right endpoint. Squaring the claimed modulus bounds gives exact rational comparisons. The same concavity and opposite endpoint signs certify the gap root.

For the full independent relative box of classical RK4, \(G=2\) by (7), so the robust initial gap instead satisfies \(y_\varepsilon\sim(144\varepsilon)^{1/4}\). These facts explain why a mathematically exact reach can be destroyed by a minuscule storage perturbation even when excessive per-step growth is very small. They do not replace evaluation of the actual stored stability polynomial or of contextual long-time amplification.

## Exact replay

The dependency-free verify.js compares direct exact complex-rational corner evaluations, derivative path sums, and the positive moment recursion; checks corner interpolation, first relative derivatives and the normalized tangent-circle polynomial; tests binary rounding through 256 significant bits exactly; verifies imaginary gap and binary32 peak brackets, the real-axis contact example, two-stage signed/unsigned closed formulas, implicit midpoint's exact disk, and the fixed-clock order-three family. These exact identity/sample checks supplement the analytical proofs, not replace them. Run `node verify.js` and compare with `expected.json`.
