# Optimal conventional principal-error norms for four-stage fourth-order explicit RK

## Result

Over the real numbers, among all explicit four-stage order-four Runge–Kutta tableaux, the ordinary maximum absolute conventional principal-error coefficient is minimized at 1/120. This bound alone is not selective: classical RK4 and the 3/8 rule both attain it. The lexicographically minimal decreasing list of absolute principal-error coefficients, the minimum sum of those absolute coefficients, and the minimum Euclidean norm of those coefficients each select a **unique** tableau. The three tableaux are different.

Here the conventional principal-error coefficient of a rooted tree t of order five is

\[
e_t\coloneqq\frac{\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)}, \tag{1}
\]

where σ(t) is the tree symmetry factor. This is the coefficient of its elementary differential in the principal local error. It is **not** the relative principal order-condition residual.

| Objective | Optimal c₂ | Optimal c₃ | Minimum |
|---|---:|---:|---|
| Lexicographic decreasing absolute errors | .350095966678659 | .583866822862892 | First two entries 1/120; next four .00103966736086128 |
| ℓ₁ | .371615106010775 | .600000000000000 | .0210894992104976 (approximately) |
| ℓ₂ | .357739385903754 | .591489553794363 | .01197745053729022 |

The exact tableaux and root certificates appear in `results.json`. The proof below does not assume distinct abscissae for the original method; the optimizing sublevel restrictions exclude every repeated-clock or zero-factor exceptional family. The Python replay uses exact rational arithmetic for all symbolic identities, inequalities and root isolation. Decimal approximations are not used to establish the optima.

## 1. Reduce every candidate to two clocks and one residual

The eight order conditions of order at most four are

\[
\begin{gathered}
\mathbf b^T\!\mathbf1=1,\quad
\mathbf b^T\!\mathbf c=1/2,\quad
\mathbf b^T\!\mathbf c^{\odot2}=1/3,\quad
\mathbf b^T\!A\mathbf c=1/6,\\
\mathbf b^T\!\mathbf c^{\odot3}=1/4,\quad
\mathbf b^T\!CA\mathbf c=1/8,\quad
\mathbf b^T\!A\mathbf c^{\odot2}=1/12,\quad
\mathbf b^T\!A^2\mathbf c=1/24,
\end{gathered}\tag{2}
\]

where \(\mathbf c=A\mathbf1\) and \(C=\operatorname{diag}(\mathbf c)\).

First show that the last clock is necessarily one. The strictly lower-triangular four-stage structure gives

\[
b_4a_{43}a_{32}c_2=1/24.
\]

In particular, \(c_2\ne0\). Define

\[
\mathbf q\coloneqq2A\mathbf c-\mathbf c^{\odot2}.\tag{3}
\]

Then q₂=−c₂²≠0 and the order conditions give \(\mathbf b^T\mathbf q=\mathbf b^T C\mathbf q=0\). The matrix of the two functionals \(\mathbf b^T\), \(\mathbf b^T C\) on \(\mathbf c,\mathbf c^{\odot2}\) has determinant 1/72. Hence the three vectors \(\mathbf c,\mathbf c^{\odot2},\mathbf q\) are linearly independent. Their first coordinates vanish, so adjoining \(\mathbf1\) gives a basis of \(\mathbb R^4\).

By (2), the row vector \(\mathbf b^T(I-C)-\mathbf b^T\!A\) annihilates \(\mathbf1,\mathbf c,\mathbf c^{\odot2},A\mathbf c\), also a basis. Therefore every candidate satisfies

\[
\mathbf b^T\!A=\mathbf b^T(I-C),\qquad c_4=1.\tag{4}
\]

The final equality follows from the fourth coordinate of the first, since the fourth column of A is zero and b₄≠0.

Write

\[
x\coloneqq c_2,\qquad y\coloneqq c_3,
\qquad N\coloneqq3-5x-5y+10xy.\tag{5}
\]

The quadrature moments of (2), together with the polynomial \(t(t-x)(t-y)(t-1)\) vanishing at every clock, give

\[
\mathbf b^T\!\mathbf c^{\odot4}=(3-x-y+2xy)/12.
\]

Subtracting \(\mathbf b^T\!CA\mathbf c\) from \(\mathbf b^T\!A\mathbf c\) shows that \(b_3(1-y)(A\mathbf c)_3=1/24\), implying y≠1. Multiplying that identity by 1+y gives \(\mathbf b^T\!C^2A\mathbf c=(3-y)/24\). Explicitness also gives \(\mathbf b^T\!A^2\mathbf c^{\odot2}=x/24\). Combined with (4), these identities determine eight of the nine principal residuals without assuming distinct nodes.

For convenience scale every residual by the same factor 240; this does not change any optimizer.

| Elementary weight | Tree factorial | Symmetry factor | Scaled conventional error |
|---|---:|---:|---:|
| \(\mathbf b^T\!A^3\mathbf c\) | 120 | 1 | −2 |
| \(\mathbf b^T\!CA^2\mathbf c\) | 30 | 1 | 2 |
| \(\mathbf b^T\!A^2\mathbf c^{\odot2}\) | 60 | 2 | 5x−2 |
| \(\mathbf b^T\!CA\mathbf c^{\odot2}\) | 15 | 2 | 2−5x |
| \(\mathbf b^T\!AC A\mathbf c\) | 40 | 1 | 2(5y−3) |
| \(\mathbf b^T\!C^2 A\mathbf c\) | 10 | 2 | 3−5y |
| \(\mathbf b^T\!\mathbf c^{\odot4}\) | 5 | 24 | N/6 |
| \(\mathbf b^T\!A\mathbf c^{\odot3}\) | 20 | 6 | −2N/3 |
| \(\mathbf b^T(A\mathbf c)^{\odot2}\) | 20 | 2 | S |

The final entry is

\[
S\coloneqq120\mathbf b^T(A\mathbf c)^{\odot2}-6.\tag{6}
\]

In each optimization we will derive a sublevel set forcing 0<x<y<1 and x≠1/2. For these generic clocks, define

\[
D\coloneqq3-4x-4y+6xy.\tag{7}
\]

Quadrature determines the weights uniquely:

\[
\begin{aligned}
b_2&=\frac{2y-1}{12x(y-x)(1-x)},\\
b_3&=\frac{1-2x}{12y(y-x)(1-y)},\\
b_4&=\frac{D}{12(1-x)(1-y)},\\
b_1&=1-b_2-b_3-b_4.
\end{aligned}\tag{8}
\]

The two nonzero entries of \(A\mathbf c\) are

\[
k\coloneqq(A\mathbf c)_3=\frac{y(y-x)}{2(1-2x)},
\qquad
l\coloneqq(A\mathbf c)_4=\frac{(1-x)(3-4y)}{2D}.\tag{9}
\]

Indeed, \(b_3 k(1-y)=1/24\) and \(b_4l=1/6-b_3k\). The tableau is then determined:

\[
\begin{aligned}
a_{21}&=x,&a_{32}&=k/x,&a_{31}&=y-a_{32},\\
a_{43}&=b_3(1-y)/b_4,&a_{42}&=(l-a_{43}y)/x,&a_{41}&=1-a_{42}-a_{43}.
\end{aligned}\tag{10}
\]

Conversely these formulas satisfy all eight conditions (2) whenever the displayed denominators are nonzero. The quadrature moments follow from the Lagrange weights (8). For the other four, substitute \(b_3k(1-y)=1/24\), \(b_3k+b_4l=1/6\), and \(b_4a_{43}y(y-x)=(1-2x)/12\). This proves existence as well as uniqueness for the specified clocks.

Substitution into (6) gives the rational expression

\[
S=\frac{5}{2(1-y)}
\left(\frac{y(y-x)}{1-2x}
+\frac{(1-x)(3-4y)^2}{D}\right)-6.
\tag{11}
\]

Equivalently, in the transformed coordinates

\[
d\coloneqq 1-2x,\qquad a\coloneqq2y-1,\qquad H\coloneqq1+d-a(1+3d)=2D,\tag{12}
\]

we have

\[
N=\frac{1-5da}{2},\qquad
S=\frac{(5+15d)a^2+(7d^2-26d+5)a+d^2+d}{4dH}.
\tag{13}
\]

## 2. Lexicographic minimization

The first two decreasing absolute errors are bounded below by 2 because two errors are fixed at ±2. A witness at x=7/20, y=7/12 has all other absolute errors at most 1/4. Thus minimizing the largest remaining error suffices for the next lexicographic step; the first two errors are already optimally fixed. We prove that this next step has a unique optimal tableau.

If all seven remaining scaled errors are at most r≤1/4, the errors 5x−2 and 2(5y−3) force

\[
7/20\le x\le9/20,
\qquad 23/40\le y\le5/8.
\tag{14}
\]

This excludes exceptional families: x,y are distinct in (0,1), x<1/2, and D≥31/80. Hence (8)–(13) apply.

On (14), S strictly increases in both x and y. For x, differentiation of (11) yields a positive prefactor times

\[
\frac{y}{(1-2x)^2}-\frac{(3-4y)^2}{D^2}
\ge\frac{115}{18}-\frac{3136}{961}>0.
\]

For y use (13), with d∈[1/10,3/10], a∈[3/20,1/4]. Differentiation with respect to a gives

\[
S_a=\frac{5}{4dH^2}\left(2(1-d)^2(1+d)-H^2\right)>0,\tag{15}
\]

because the first term in parentheses is at least 637/500, whereas H≤203/200.

Now N>0 by (13). The error bound on 5x−2 gives d≤(1+2r)/5, while \(2N/3\le r\) gives \(5da\ge1-3r\). Consequently

\[
x\ge x_0(r)\coloneqq\frac{2-r}{5},\qquad
y\ge y_0(r)\coloneqq\frac{2-r}{2(1+2r)}.\tag{16}
\]

If y₀(r)>5/8 there is no feasible candidate. Otherwise r≥3/14 and both lower-bound clocks lie in (14). By strict monotonicity, feasibility requires

\[
S(x_0(r),y_0(r))\le r.\tag{17}
\]

The left-hand side decreases strictly with r over [3/14,1/4]. Equality in (17) has the unique solution r in (249/1000,1/4) of

\[
176r^5+508r^4-1109r^3-568r^2+619r-104=0.
\tag{18}
\]

To see this directly, substitute (16) into (11), subtract r, and simplify:

\[
S(x_0(r),y_0(r))-r
=-\frac{176r^5+508r^4-1109r^3-568r^2+619r-104}
 {4(2r+1)^2(11r^2+16r-1)}.
\]

This expression is positive at 249/1000 and equals −5/2124 at 1/4. Strict monotonicity proves the asserted unique crossing. Let r be that solution.

At x=x₀(r), y=y₀(r), the errors 5x−2, 2−5x, −2N/3, and S all have magnitude r. The other three variable errors have magnitudes

\[
\frac{17r-4}{1+2r},\qquad \frac{17r-4}{2(1+2r)},\qquad r/4.
\]

The root bracket implies that these are strictly decreasing and each is less than r. Thus the constructed tableau is feasible and attains the lower bound. Strict monotonicity in both clocks implies that equality forces x=x₀(r) and y=y₀(r); then (8)–(10) force the entire tableau. The lexicographic problem is solved without any additional tie-breaking optimization.

## 3. Sum of absolute errors

Up to the fixed contribution 4, the sum of scaled absolute errors is

\[
G\coloneqq|1-5d|+\frac32|5a-1|+\frac5{12}|1-5da|+|S|.\tag{19}
\]

We first show that every minimizer must have a=1/5 (that is, y=3/5). Reducing to one variable will then give an explicit algebraic optimum.

The rational witness d=1/4, a=1/5 gives G=17/16. Thus a minimizer must satisfy

\[
-1/80\le d\le33/80,\qquad7/120\le a\le41/120.
\tag{20}
\]

These bounds force distinct clocks 0<x<y<1 and H>0. Also 1−5da>0. If d≤0, the first and third terms of (19) already sum to at least 17/12, which is impossible. Thus d>0, including the required x≠1/2.

Minimizing the first three terms of (19) in a at fixed d gives a=1/5: the absolute-value term has slopes ±15/2, whereas the linear third term has slope −25d/12. In particular G≥|1−5d|+(5/12)(1−d), which implies d≤79/220<9/25.

On 0<d≤9/25 and a>0 in these bounds, S>0. For d≤1/5 all coefficients of its numerator as a quadratic in a are positive, since 7d²−26d+5≥2/25. For d in [1/5,9/25], that quadratic has negative discriminant: its discriminant is 49d⁴−424d³+666d²−280d+25, a convex function on this interval with negative values at both endpoints. Thus the absolute value of S in (19) can be removed.

For d≤1/5,

\[
S_d=\frac{5a}{4d^2H^2}
\left((a(1+3d))^2+4ad(1-5d)+7d^2-2d-1\right)<0.\tag{21}
\]

Indeed the expression in parentheses is at most \((41/75)^2+41/600-1<0\); use \(d(1-5d)\le1/20\). The first and third terms of (19) also strictly decrease in d there. So no minimizer lies below d=1/5.

For 1/5≤d≤9/25, differentiation in a now determines its optimal value. If a≤1/5, (15) yields

\[
S_a\le\frac{5}{4/5}\left(\frac{2(4/5)^2(6/5)}{(22/25)^2}-1\right)<15/2.
\]

Therefore the derivative of G for a<1/5 is negative: the slope −15/2 from the absolute-value term dominates. If a≥1/5, then H≤4/5+(2/5)(9/25), and \(2(1-d)^2(1+d)\ge2(16/25)^2(34/25)\). These bounds make Sₐ positive. The slope 15/2 from the absolute-value term dominates the negative slope −25d/12 of the third term, so the derivative of G for a>1/5 is positive. Consequently a=1/5 is the unique minimizer in a throughout this range.

Substituting into (19), the remaining univariate objective is

\[
G(d,1/5)=\frac{55d-7}{12}+\frac{3(d-1)(2d-1)}{4d(d+2)}.\tag{22}
\]

Its second derivative is −3(7d³−3d²−6d−4)/(2d³(d+2)³), strictly positive on [1/5,9/25]. Its first derivative vanishes exactly when

\[
55d^4+220d^3+283d^2-18d-18=0.\tag{23}
\]

The derivative has opposite signs at the two endpoints, so this polynomial has a unique such root. At that root, together with a=1/5, the tableau from (8)–(10) attains the global minimum. Since the sublevel bound (20) applied to every original tableau without genericity assumptions, the proof excludes all exceptional families as well.

## 4. Euclidean norm

The squared norm of the scaled residual vector is 8+F, where

\[
F\coloneqq\frac12(1-5d)^2+\frac54(5a-1)^2
+\frac{17}{144}(1-5da)^2+S^2.
\tag{24}
\]

A rational witness at d=2/7, a=11/60 gives

\[
F=168656218601/640563323904<17/64.
\]

Hence any minimizer must have |1−5d|<3/4 and |5a−1|<1/2, implying

\[
1/20<d<7/20,\qquad 1/10<a<3/10.\tag{25}
\]

Again the clocks are distinct and all generic formulas apply. The arguments for positivity of N, H and S from Section 3 apply on this rectangle. For d≤1/5,

\[
F_d=5(5d-1)-\frac{85}{72}a(1-5da)+2SS_d<0,
\]

using (21). Thus a minimizer lies in the compact rectangle

\[
B\coloneqq[1/5,7/20]\times[1/10,3/10].\tag{26}
\]

Every point of this rectangle gives a valid order-four tableau by (8)–(10). The rational witness is inside B. The boundaries a=1/10, a=3/10 and d=7/20 exceed its objective solely from the first or second square in (24). The boundary d=1/5 has strictly negative derivative in the inward d-direction. It follows that a global minimum exists and lies in the interior of B, and every such minimum is a stationary point.

### Exact convexity certificate

We will show that F is strictly convex throughout B. Clear the positive denominators of the two leading principal Hessian minors:

\[
U\coloneqq72d^4H^4 F_{dd},\qquad
V\coloneqq5184d^6H^7\det(\nabla^2F).\tag{27}
\]

Direct symbolic differentiation gives polynomials U and V of bidegrees (8,6) and (15,9). To check their positivity on B using exact rational arithmetic, affine-transform B to [0,1]² by \(d=1/5+(3/20)u\), \(a=1/10+v/5\). For a polynomial of bidegree (n,m) in the resulting variables, the tensor-product Bernstein coefficient indexed by (k,l) is the sum

\[
\sum_{i\le k,,j\le l}p_{ij}
\frac{\binom{k}{i}\binom{l}{j}}{\binom{n}{i}\binom{m}{j}},
\]

where pᵢⱼ are its ordinary power coefficients. The Bernstein basis functions are nonnegative and sum to one on [0,1]². An exact computation, reproduced by `exact_certificate.py`, gives:

| Polynomial | Number of coefficients | Smallest Bernstein coefficient |
|---|---:|---:|
| U | 63 | 2450308448/244140625 |
| V | 160 | 204147816165844992/95367431640625 |

Both minima are positive. Positive definiteness of the Hessian follows throughout B by the two-by-two principal-minor criterion; therefore F is strictly convex. The unique stationary point in B is its global minimum, hence supplies the unique globally optimal four-stage order-four tableau.

### Independent algebraic isolation

For an exact algebraic description of the optimum, clear denominators in F_d=F_a=0. The numerator polynomials have bidegrees (7,5) and (7,4). Their resultant with respect to a factors, up to a nonzero constant, as

\[
(d+1)^5d^6(3d+1)^6(d-1)^{12}R_{28}(d),
\]

where the exact degree-28 polynomial R₂₈ is supplied in `results.json`. A rational Sturm computation yields variations 14 and 13 at 1/5 and 7/20 respectively. Thus precisely one root lies in that interval, and the other displayed factors do not vanish on it. At that d, Fₐₐ>0 also follows directly from S>0 and Sₐₐ>0 by differentiating (15) and (24); therefore at most one a solves the stationary equation. This independently confirms the uniqueness result and isolates the optimizer.

The decimal clocks and norm at this unique real solution are

\[
\begin{aligned}
x&\approx0.357739385903753655867686888351,\\
y&\approx0.591489553794362755805626594324,\\
\|\mathbf e\|_2&\approx0.0119774505372902235423769750418.
\end{aligned}
\]

The script also checks a rational isolating interval for d and uniformly signed derivative numerators at the endpoints of an isolating interval for a. Thus the reported approximations accompany exact algebraic definitions, not an unsupported numerical optimization.

## Replay

\(\texttt{python exact_certificate.py}\) verifies the generic tableau and all nine scaled residual formulas, the monotonicity identities, the exact inequalities and witnesses, the Bernstein certificate, resultant factorization, Sturm counts, rational isolation intervals and the tableau evaluations. It uses SymPy and does not require a numerical ODE solver. This is a mathematical proof with exact rational computation as indicated above, not yet a Lean kernel certificate.
