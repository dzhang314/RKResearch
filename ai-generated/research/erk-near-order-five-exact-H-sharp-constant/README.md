# Sharp leading coefficient-cap constant in the five-stage exact-H class

Consider real five-stage explicit tableaux satisfying the twelve identities H (all eight order conditions through order four, and the four order-five unary-root identities). As before let
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le5}|t!\,\mathbf b^T\boldsymbol\Phi_t(A)-1|.
\]
Let \(\delta_H(R)\) be the minimum of \(\delta\) in this class among tableaux with \(M\le R\), for sufficiently large coefficient caps \(R\). (The class in that cap is compact and nonempty.)

**Theorem.**
\[
 \boxed{\displaystyle
   \lim_{R\to\infty} R^2\delta_H(R)
     =\frac7{96}+\frac{17\sqrt6}{576}
     =0.145210634769642\ldots .}                                  \tag{1}
\]
Earlier work established the quadratic exponent and an explicit algebraic path with this limiting product. The new result shows optimality of that leading constant in the full exact-H class, not merely along the parametrized construction. We do not claim this leading constant optimal in the unrestricted approximate-order-five class, or even in the entire exact-order-four class.

## 1. Necessary limits of any asymptotically competitive tableaux

Use the notation of the source-hashed exact-H packet:
\[
\begin{gathered}
 \mathbf c=A\mathbf1,\quad C=\operatorname{diag}(\mathbf c),\quad\mathbf d=A\mathbf c,\quad
 u=c_2,\ v=c_3,\ c_4=1,\ w=c_5,\\
 B=b_5a_{54},\quad z=a_{43},\quad D=a_{32}u,\quad E=d_4,\quad
 Z=10uv-5u-5v+3,\quad L=50uv-20u-20v+9 .
\end{gathered}
\]
Vector powers are entrywise. The following relations are exact H consequences even at repeated abscissae:
\[
\begin{gathered}
 BzD=1/120,\quad (2-5u)D=v(v-u),\quad
 (1-v)BE=(3-5v)/120,\\
 b_4(1-w)=B(7-8w),\quad Z=60B(1-u)(1-v).
\end{gathered}
\tag{2}
\]
Here \(u,D,B,z,b_5\ne0,\ v\ne1,\ w\ne1\). The four relative residuals
\[
\begin{aligned}
 5\mathbf b^T\mathbf c^4-1&=-(w-1)L/12,\\
 10\mathbf b^T C^2\mathbf d-1&=(20v-9)(w-1)/12,\\
 15\mathbf b^T CA\mathbf c^2-1&=(10u-3)(w-1)/4,\\
 30\mathbf b^T CA\mathbf d-1&=-3(w-1)/4
\end{aligned}
\tag{3}
\]
also hold unconditionally.

Suppose \(M\to\infty\) along any sequence in H for which \(\delta M^2\) is bounded. Then \(\delta\to0,\ w\to1\) by (3). Relation (2) yields
\[
 |B|\le C M|w-1|\le C' M\delta=O(M^{-1}),\qquad M|B|=O(1).
 \tag{4}
\]
The chain gives \(|D|\ge1/(120M|B|)\), bounded away from zero.

We first exclude unbounded \(u,v\) and \(D\). If either \(|u|\) or \(|v|\) diverges, the third or second residual in (3) gives a bound on its product with \(|w-1|\): for example \(|u||w-1|=O(\delta)\) when \(|u|\to\infty\). Then (4) improves to \(M|B|\to0\), forcing \(|D|\to\infty\). If \(|u|,|v|\to\infty\), divide \(Z=60B(1-u)(1-v)\) by \(uv\), obtaining the contradiction \(10=0\). If \(|u|\to\infty\) while \(v\) is bounded, the same identity divided by \(u\) implies \(v\to1/2\); the second identity in (2) gives \(D\to1/10\), contradiction.

The two remaining limit types with \(|D|\to\infty\) are:
* Bounded \(u,v\): \((2-5u)D=v(v-u)\) forces \(u\to2/5\), and \(Z\to0\) then gives \(v\to1\).
* Bounded \(u\) and \(|v|\to\infty\): divide the equation for \(Z\) by \(v\) to obtain \(u\to1/2\).

Both are impossible by the following exact square-moment identity from the universal quadratic lower proof. Define
\[
\begin{gathered}
 \mathbf P=\mathbf c^2-u\mathbf c-(2-5u)\mathbf d,\quad
 p_0=\mathbf b^T\mathbf P=u/3,\quad q_0=\mathbf b^T C\mathbf P=7u/24,\quad
 m_0=\mathbf b^T\mathbf P^2,\\
 f(x)=x(x-u)(x-v),\quad T=\mathbf b^Tf(\mathbf c),\quad j=q_0-wp_0,\\
 S=(1-w)T-24Bj f(1)/u,\qquad
 H=\frac{(p_0-q_0)^2 f(w)-(q_0-wp_0)^2 f(1)}{1-w}.
\end{gathered}
\]
Because \(\mathbf P\) is supported on stages four and five with \(P_4=u/(24B)\), the two-point identity gives
\[
                              u j T/24=B(m_0 S-H).                \tag{5}
\]
All divisions are valid since \(u,B,w-1,b_5\ne0\); \(H\) is a polynomial affine in \(v\), by cancellation at \(w=1\). The square moment \(m_0\) is bounded whenever \(u\) is bounded, using the approximate moments through order five and direct expansion of \(\mathbf P^2\).

For bounded \(u,v\to(2/5,1)\), \(j\to-u_0/24\ne0\), \(T\to1/4-(u_0+v_0)/3+u_0v_0/2=-1/60\), and \(S,H,m_0\) are bounded. This contradicts (5) since \(B\to0\). For \(u\to1/2,|v|\to\infty\), divide (5) by \(v\): \(T/v\to-1/12\), \(S/v,H/v\) bounded, and again the left side has a nonzero limit and right side zero. Thus no possible unbounded-clock or unbounded-\(D\) subsequence survives. All of \(u,v,D\) must be bounded.

Next \(u\) is bounded away from zero. If \(u\to0\) on a subsequence, \(Z\to0\) gives \(v\to3/5\), \((2-5u)D=v(v-u)\) gives \(D\to9/50\), and (2) gives \(BE\to0\). But
\[
 B u a_{42}=BE-Bzv=BE-v/(120D)\longrightarrow-1/36 ,
\]
whereas \(|Bu a_{42}|\le M|B||u|\to0\) by (4). Contradiction.

Now pass to any convergent subsequence \(u\to u_0,\ v\to v_0\). Its limits satisfy \(u_0\ne0\), and (5), with \(B\to0\) and bounded \(m_0,S,H\), forces \(T\to0\). Also \(Z\to0\). In particular,
\[
 3-4(u_0+v_0)+6u_0v_0=0,\qquad
 3-5(u_0+v_0)+10u_0v_0=0 .
\]
Subtracting gives \(u_0+v_0=4u_0v_0\), hence
\[
         u_0+v_0=6/5,\quad u_0v_0=3/10,\quad
         \{u_0,v_0\}=\{(6+\sqrt6)/10,(6-\sqrt6)/10\}.              \tag{6}
\]
The argument did not need to assume a nonsingular rational tableau parametrization; it works at all degeneracies until (6) forces the limiting generic branches.

## 2. Lower bound on the constant at each limiting branch

For either branch in (6), \(D\to D_0=v_0(v_0-u_0)/(2-5u_0)\ne0\). Define
\[
 z_0=\frac1{20D_0},\qquad E_0=\frac{3-5v_0}{20(1-v_0)},\qquad
 y_0=\frac{E_0-z_0 v_0}{u_0},\qquad
 A_0=\max(|z_0|,|y_0|,|z_0+y_0|).
 \tag{7}
\]
Because \((1-u_0)(1-v_0)=1/10\), \(Z/B\to6\). Relation (2) and \(E=a_{42}u+zv,\ a_{41}=1-a_{42}-z\) give
\[
                  Z(a_{41},a_{42},a_{43})
                        \longrightarrow(-y_0-z_0,y_0,z_0).
\]
Consequently \(\liminf |Z|M\ge A_0\), so \(\liminf |B|M\ge A_0/6\).

By (3), \(\delta\ge |w-1|\) times a number tending to
\[
 C_0=\max\left(\frac{|20v_0-9|}{12},
                \frac{|10u_0-3|}{4},\frac34\right),
\]
where \(L\to0\) at the two roots (6). Also
\(|w-1|M\ge |8w-7||B|\) because \(b_4=(8w-7)B/(w-1)\) and \(|b_4|\le M\). Hence
\[
                       \liminf\delta M^2\ge C_0 A_0/6 .           \tag{8}
\]
The two constants in (8), by exact radical arithmetic, are
\[
 c_+=\frac7{96}+\frac{17\sqrt6}{576},\qquad
 c_-=\frac1{12}+\frac{5\sqrt6}{192},
\]
respectively for \(u_0=(6+\sqrt6)/10\) and \(u_0=(6-\sqrt6)/10\). Their difference \(c_--c_+=(3-\sqrt6)/288>0\). Thus every sequence with \(\delta M^2\) bounded has lower limiting product at least \(c_+\). Sequences with unbounded product cannot give a smaller finite lower limit, so this covers the asymptotic optimum.

## 3. Achievement and the coefficient cap

The earlier exact-H packet constructed an algebraic branch with \(Z=\varepsilon\to0^+\), \(w-1=\lambda\varepsilon^2\), and the remaining square residual exactly zero. On the \(+\) branch of (6), taking the balanced \(\lambda=1/(6A_0)\) gives
\[
 \varepsilon M(\varepsilon)\to A_0,\qquad
 \delta(\varepsilon)M(\varepsilon)^2\to c_+ .
\]
For any fixed \(\eta>0\) choose \(\varepsilon=(1+\eta)A_0/R\). It is feasible for the cap \(R\) for all sufficiently large \(R\), because \(M(\varepsilon)/R\to1/(1+\eta)<1\). Therefore
\(\limsup_{R\to\infty} R^2\delta_H(R)\le(1+\eta)^2c_+\), and letting \(\eta\to0\) gives upper limit at most \(c_+\).

Conversely, along coefficient caps \(R\to\infty\), minimizers exist by compactness and H's closed polynomial conditions. Their \(\delta R^2\) is bounded by the approaching path. Their actual coefficient sizes \(M\le R\) must diverge, since otherwise \(\delta\to0\) would limit to a forbidden exact order-five tableau. Thus the lower limit argument (8) applies and
\(\liminf\delta R^2\ge\liminf\delta M^2\ge c_+\). This proves (1).

This result is an exact real asymptotic, not a fitted rate or constant. It uses the general two-point support identity rather than the rational square-residual numerator, reducing the classification of limiting clocks to two quadratic moment equations. The accompanying `verify.py` checks these equations, the constants in (7)–(8), and the nonzero divided limit obstructions. The construction and universal support identity are source-hashed separately. An independent worker audited the limiting classification, the branch constants and their exact comparison, and the coefficient-cap minimizer/path limits; all checks passed. No Lean-native proof is claimed.
