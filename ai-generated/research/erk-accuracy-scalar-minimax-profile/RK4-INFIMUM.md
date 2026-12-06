# Scalar autonomous minimax for ERK4(4) has no minimizer

Let the scalar autonomous principal-error constant be defined by equation (3) of [README.md](README.md). Over all real four-stage explicit Runge–Kutta tableaux of classical order four, its infimum is \(1/120\), and no tableau attains it.

There is a sharp quantitative obstruction. Set

\[
 M\coloneqq\max_{i,j}\{|a_{ij}|,|b_i|\},
 \qquad
 \delta\coloneqq\mathcal E^{\rm sc}_5-1/120. \tag{1}
\]

Along every sequence of such tableaux for which \(\delta\to0\),

\[
 \liminf M\delta\ge\frac{11}{8640}. \tag{2}
\]

An explicit rational family attains this asymptotic bound. Its coefficients diverge, and its sharp **vector-valued** Euclidean principal-error constant tends to \(1/30\), four times the scalar infimum. Thus the scalar optimum is neither a well-conditioned finite tableau nor a useful replacement for the full vector error.

## 1. Every four-stage order-four tableau has a strictly larger scalar constant

We first obtain two scalar coefficients that force strict inequality, without assuming distinct abscissae.

The four-vertex chain condition gives \(b_4a_{43}a_{32}a_{21}=1/24\), so \(b_4\) and \(c_2=a_{21}\) are nonzero. Define

\[
 \mathbf q\coloneqq2A\mathbf c-\mathbf c^{\odot2}. \tag{3}
\]

The order conditions imply \(\mathbf b^T\mathbf q=\mathbf b^TC\mathbf q=0\). On \(\mathbf c,\mathbf c^{\odot2}\), the two linear functionals \(\mathbf b^T,\mathbf b^TC\) have evaluation matrix

\[
 \begin{pmatrix}1/2&1/3\\1/3&1/4\end{pmatrix}
\]

with nonzero determinant \(1/72\). Since \(q_2=-c_2^2\ne0\), the three vectors \(\mathbf c,\mathbf c^{\odot2},\mathbf q\) are linearly independent. Their first coordinates vanish; adjoining \(\mathbf1\) gives a basis of \(\mathbb R^4\). Equivalently, \(\mathbf1,\mathbf c,\mathbf c^{\odot2},A\mathbf c\) form a basis.

The order conditions show that \(\mathbf b^T(I-C)-\mathbf b^T\!A\) vanishes on each of these four vectors. Hence

\[
 \mathbf b^T\!A=\mathbf b^T(I-C),
 \qquad c_4=1. \tag{4}
\]

The second identity follows from the fourth coordinate and \(b_4\ne0\).

Write

\[
 x\coloneqq c_2,\qquad y\coloneqq c_3,\qquad
 N\coloneqq3-5x-5y+10xy,\qquad
 K\coloneqq3-5y-\tfrac23N. \tag{5}
\]

The polynomial \(t(t-x)(t-y)(t-1)\) vanishes at all four abscissae. Applying the first four quadrature conditions gives

\[
 \mathbf b^T\mathbf c^{\odot4}
   =\frac{3-x-y+2xy}{12}
   =\frac15+\frac{N}{60}.
\]

By (4), \(\mathbf b^T\!A\mathbf c^{\odot3}=1/20-N/60\).
Also, the first two coordinates of \(A\mathbf c\) vanish, so
\(\mathbf b^T(I-C)A\mathbf c=b_3(1-y)(A\mathbf c)_3=1/24\). Consequently

\[
 \mathbf b^TC^2A\mathbf c
 =\mathbf b^T\!A\mathbf c-\frac{1+y}{24}
 =\frac{3-y}{24}.
\]

The scalar elementary differentials of these three trees have
outdegree profiles \((4),(1,3),(1,3)\), respectively, after setting
\(f(0)=1\). Their conventional coefficients are

\[
 \frac{N}{1440},\qquad-\frac{N}{360},\qquad
 \frac{3-5y}{240}.
\]

The five-vertex chain gives the fixed coefficient \(-1/120\).
Let \(a_j\) denote the scalar derivative \(f^{(j)}(0)\). The choices
\(a_1=1,a_2=0\) therefore reduce the entire grade-five principal polynomial to

\[
 -\frac1{120}+\frac{K}{240}a_3+\frac{N}{1440}a_4 .
\]

Both remaining derivative signs may be chosen independently. Thus

\[
 \delta\ge \frac{|K|}{240}+\frac{|N|}{1440}. \tag{6}
\]

This inequality holds for every four-stage order-four explicit tableau, including all exceptional abscissa configurations. Equality \(\delta=0\) would imply \(N=K=0\), then \(y=3/5\) and \(x=0\), contradicting the four-vertex chain condition. This proves strict inequality.

It also supplies the quantitative part of the argument. The identity

\[
 N/3-K=(10y-5)x
\]

and (6) give

\[
 \delta\ge \frac{|(10y-5)x|}{480}. \tag{7}
\]

In particular every sequence with \(\delta\to0\) has \(y\to3/5\) and \(x\to0\).

## 2. Reconstruct the tableau near these limiting abscissae

This step determines the coefficient growth on every possible near-minimizing sequence, and produces tableaux approaching the lower bound. Since \(x\ne0\), the forced limits make the abscissae \(0,x,y,1\) distinct for all sufficiently late elements of any such sequence. No assumption of distinct abscissae was used in the preceding step.

Set

\[
 D\coloneqq3-4x-4y+6xy,\qquad
 k\coloneqq(A\mathbf c)_3,\qquad l\coloneqq(A\mathbf c)_4. \tag{8}
\]

The four quadrature moments determine the output weights:

\[
 \begin{aligned}
 b_2&=\frac{2y-1}{12x(y-x)(1-x)},&
 b_3&=\frac{1-2x}{12y(y-x)(1-y)},\\
 b_4&=\frac{D}{12(1-x)(1-y)},&
 b_1&=1-b_2-b_3-b_4.
 \end{aligned} \tag{9}
\]

Indeed these are the integrals of the four Lagrange cardinal polynomials on \([0,1]\). The identities \(b_3(1-y)k=1/24\), \(b_3k+b_4l=1/6\), and (4) then determine the remaining tableau:

\[
 \begin{gathered}
 k=\frac{y(y-x)}{2(1-2x)},\qquad
 l=\frac{(1-x)(3-4y)}{2D},\\
 a_{32}=\frac{k}{x},\qquad
 a_{43}=\frac{b_3(1-y)}{b_4},\qquad
 a_{42}=\frac{l-a_{43}y}{x},\\
 a_{31}=y-a_{32},\qquad a_{41}=1-a_{42}-a_{43}.
 \end{gathered} \tag{10}
\]

Conversely these formulas with \(a_{21}=x\), and all other entries zero where forced by explicitness, satisfy all eight order conditions whenever the displayed denominators are nonzero. The exact replay checks those eight identities.

As \((x,y)\to(0,3/5)\), the finite quantities in (9)–(10) satisfy

\[
 b_3\to125/216,\quad b_4\to1/8,\quad
 k\to9/50,\quad l\to1/2,\quad a_{43}\to50/27.
\]

It follows that

\[
 (xa_{31},xa_{32},xa_{41},xa_{42},xb_1,xb_2)
 \longrightarrow
 (-9/50,9/50,11/18,-11/18,-1/36,1/36).
\]

Every other coefficient multiplied by \(x\) tends to zero. Thus

\[
 |x| M\longrightarrow 11/18. \tag{11}
\]

Combining (7) and (11) proves (2).

## 3. An attaining asymptotic family

Choose \(x>0\) tending to zero and set

\[
 y\coloneqq\frac{3+10x}{5+20x}. \tag{12}
\]

The tableau (9)–(10) is well defined for all sufficiently small positive \(x\) and is rational whenever \(x\) is rational. Equation (12) makes \(K=0\) and \(N=3x/(1+4x)\).

For completeness consider all five scalar profile coefficients at grade five. Strict triangularity gives \(\mathbf b^T\!A^2\mathbf c^{\odot2}=x/24\), and (4) gives \(\mathbf b^TC A\mathbf c^{\odot2}=(2-x)/24\). Thus the coefficient of \(a_2^2\) is \((2-5x)/240\). The scalar polynomial on the family (12) is

\[
 -\frac{a_1^4}{120}+B a_1^2a_2+
 \left(\frac1{120}-\frac{x}{48}\right)a_2^2
 +\frac{x}{480(1+4x)}a_4 . \tag{13}
\]

Here \(B\) denotes the sum of the conventional coefficients of the four trees with profile \((1,1,2)\). These are respectively \(\mathbf b^TC A^2\mathbf c,\mathbf b^T\!A^2\mathbf c^{\odot2},\mathbf b^T\!AC A\mathbf c,\mathbf b^T(A\mathbf c)^{\odot2}\). The first two coefficients tend to \(1/120,-1/120\). The third tends to zero since \(\mathbf b^T\!AC A\mathbf c=y/24\). The fourth tends to zero since

\[
 b_3 k^2+b_4 l^2\longrightarrow 3/160+1/32=1/20.
\]

All four coefficients are rational functions with removable singularities at \((0,3/5)\), as seen from these same formulas. Therefore \(B=O(x)\) along (12). The independent symbolic replay also gives \(B/x\to1/160\).

Put \(a=1/120\) and \(C_0=a-x/48>0\) for sufficiently small \(x\). The variable \(a_4\) can independently increase the absolute value of the first three terms in (13) by its coefficient \(x/[480(1+4x)]\). On \(|a_1|,|a_2|\le1\), put \(v=a_1^2\in[0,1]\). Completing the square twice gives

\[
 \begin{aligned}
 a v^2-Bv a_2-C_0 a_2^2
  &\le a+\frac{B^2}{4C_0},\\
 -a v^2+Bv a_2+C_0a_2^2
  &\le C_0+\frac{B^2}{4a}.
 \end{aligned}
\]

The first bound is attained at \(v=1,a_2=-B/(2C_0)\), an admissible point for small \(x\). The second is strictly less than \(a\), since \(B=O(x)\). Thus for sufficiently small positive \(x\) the scalar constant of (13) is exactly

\[
 \mathcal E^{\rm sc}_5
 =\frac1{120}+\frac{x}{480(1+4x)}+\frac{B^2}{4C_0}. \tag{14}
\]

This proves both the infimum and \(\delta/x\to1/480\). With (11), \(M\delta\to11/8640\), showing the sharpness of (2).

There is an equivalent coefficient-cap formulation. For sufficiently large \(L\), let \(m(L)\) be the minimum scalar constant among four-stage order-four explicit tableaux with \(M\le L\). The feasible set is a nonempty compact set: the polynomial order conditions are closed, the coefficients are bounded, and the scalar maximum is continuous. Formula (11) is \(M(x)=11/(18x)+O(1)\) on (12), so (14) provides a feasible family with \(L[m(L)-1/120]\) approaching at most \(11/8640\). Applying (2) to actual minimizing tableaux gives the matching lower limit:

\[
 \lim_{L\to\infty}L\bigl(m(L)-1/120\bigr)=11/8640. \tag{15}
\]

## 4. Full vector-valued error of every scalar near-minimizer

The limiting abscissae from (6) and formulas (9)–(10) force the same principal residual limit for every scalar near-minimizing sequence, not only (12). All nine conventional coefficients vanish except the following four limiting values:

| Elementary weight | Limiting coefficient |
|---|---:|
| \(\mathbf b^T\!A^3\mathbf c\) | \(-1/120\) |
| \(\mathbf b^T C A^2\mathbf c\) | \(1/120\) |
| \(\mathbf b^T\!A^2\mathbf c^{\odot2}\) | \(-1/120\) |
| \(\mathbf b^T C A\mathbf c^{\odot2}\) | \(1/120\) |

These are exactly the four-tree subspace studied in the [sharp Euclidean norm theorem](../erk-accuracy-euclidean-minimax/README.md). In that theorem's order \(([[t]],[[u]],[t,\bullet],[u,\bullet])\), the coefficient vector is \((-1,-1,1,1)/120\). Its sharp Euclidean constant is \(4/120=1/30\), attained by taking the two proper-subtree differentials parallel in the explicit norm-attaining construction there. By the triangle inequality, that sharp constant is Lipschitz continuous in the principal coefficient vector with its conventional \(\ell^1\) norm. Hence \(\mathcal E_5\to1/30\) along every scalar near-minimizer.

The limiting conventional coefficient \(\ell^1,\ell^2\) norms are also \(1/30,1/60\), respectively. The [previous global conventional \(\ell^1\) optimizer](../erk-four-stage-order-four-principal-error-minimizers/README.md), whose coefficient sum is approximately .0210895, already has sharp Euclidean error at most that sum, below \(1/30\).

This is an exact obstruction to using the sharp scalar autonomous norm as a general RK accuracy optimization objective. It does not concern ordinary stage-count lower bounds, and does not assert that a particular finite-precision implementation must have large actual error on every problem.

## Replay

`rk4_scalar_infimum.py` independently verifies all eight order conditions in (9)–(10), computes all nine grade-five conventional coefficients by a symbolic rooted-tree recurrence, checks the grouped polynomial identities, the limit of \(B/x\), and every scaled tableau coefficient and principal residual limit. Output: `rk4-scalar-infimum.json`. The universal argument, attainment asymptotics and Euclidean norm implication are the mathematical proof above; no numerical optimization or Lean kernel result is claimed.
