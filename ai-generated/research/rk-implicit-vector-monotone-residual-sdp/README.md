# Exact residual minimax over noncommuting vector monotone stage maps

Status: independently audited written theorem with exact replay. This is the general (possibly nonlinear) monotone vector-stage problem, distinct from the common dissipative linear generator and the commuting scalar-stage derivatives in `rk-implicit-monotone-residual-convex-hull`. It uses the same specified positive-weight B norm for **stage value residuals**, not the arithmetic/iteration cost of a solver.

## 1. Exact finite Gram formulation for arbitrary state dimension

Fix a real RK matrix A and strictly positive weights b; \(B=\operatorname{diag}(b)\). Assume B-accretivity \(BA+A^\top B\succeq0\). In each stage let e_i be the difference of an approximate and exact stage value, and let
\[
 z_i\coloneqq -h(f(t_i,\widehat Y_i)-f(t_i,Y_i)),\qquad
                       r_i=e_i+\sum_j a_{ij}z_j .
\tag{1}
\]
If f is nonincreasing in the Euclidean one-sided inner product in its state,
\(\langle u-v,f(t,u)-f(t,v)\rangle\le0\), then
\[
                         \langle e_i,z_i\rangle\ge0 .
\tag{2}
\]
No commuting derivative or differentiability assumption is needed for this upper guard. For the mathematical output with constant residual correction \(\mu^\top r\), the error from the stages alone is
\[
                         E=\sum_i\mu_i r_i-\sum_i b_i z_i .
\tag{3}
\]
Choose the residual norm squared \(\sum b_i\|r_i\|^2\). Let \(R=\operatorname{diag}(B,0)\) on a 2s-dimensional index space for the vectors \((r_1,\ldots,r_s,z_1,\ldots,z_s)\). Define symmetric coefficient matrices \(C_i\) by the linear Gram functional
\[
       \langle C_i,G\rangle
          \coloneqq G_{r_i,z_i}-\sum_j a_{ij}G_{z_j,z_i}.
\]
Let \(v=(\mu,-b)\) be a column of scalars. The following finite SDP gives the exact squared worst-case response over all symmetric positive semidefinite stage maps \(z_i=D_i e_i\), all residuals, and all state dimensions:
\[
 \boxed{\quad
 {\cal K}(\mu)^2=
 \sup\left\{v^\top Gv:
 G\succeq0,\ \langle R,G\rangle=1,\
                 \langle C_i,G\rangle\ge0\ (1\le i\le s)\right\}.
 \quad}\tag{4}
\]
It is also a bound for the more general nonlinear monotone class (2). With distinct clocks it is sharp as a supremum even on smooth time-dependent linear monotone ODEs of state dimension at most 2s.

The upper direction follows by taking the true Gram of the 2s residual/slope-difference vectors. For the converse, realize any feasible G as 2s vectors in real Euclidean dimension at most 2s. Put \(e_i=r_i-\sum_j a_{ij}z_j\). For \(\varepsilon>0\), change r and e by adding \(\varepsilon z\) (leave z fixed). Then each nonzero \(z_i\) has strictly positive \(\langle e_i+\varepsilon z_i,z_i\rangle\), so the symmetric rank-one map
\[
       D_i^\varepsilon=
          \frac{z_i z_i^\top}{\langle e_i+\varepsilon z_i,z_i\rangle}
\]
is positive semidefinite and maps the new e_i to z_i; take D_i=0 when z_i=0. The stage equation \(e+A D^\varepsilon e=r+\varepsilon z\) is nonsingular. Indeed if a homogeneous solution exists, its z=D e gives \(\sum_i b_i\langle e_i,z_i\rangle\ge0\) but also \(\langle e,z\rangle_B=-\langle A z,z\rangle_B\le0\) by B-accretivity. Equality forces every \(D_i e_i=0\) since each D_i is symmetric positive semidefinite and the weights are positive. Then z=e=0. Normalize the changed vectors to unit weighted residual. As \(\varepsilon\to0^+\) their responses tend to the original Gram objective, establishing equality in (4), whether finite or infinite. This argument accounts for the boundary case of zero inner product with nonzero z in (2); no finite PSD map is assumed to realize that case exactly.

For distinct stage clocks and h=1, any such stage maps are realized by the smooth linear ODE \(f(t,y)=-D(t)y\), where \(D(t)=\sum_i D_i L_i(t)^2\succeq0\) and \(L_i\) are cardinal polynomials of the time nodes. With initial state zero the exact stages are zero, and the stage perturbation above has exactly the prescribed residual. With repeated clocks the SDP remains a universal bound, but this construction of arbitrary independent stage maps may not apply. The result is a descriptor of the chosen tableau realization, not invariant under duplicate stages.

## 2. Finite bound exactly when A is diagonally stable

For fixed \(\mu\), (4) has a strictly feasible Gram: choose \(z_i\) as s orthonormal basis vectors, and \(e_i=z_i+w_i\) where the w_i are the next s orthonormal vectors. Let \(r=e+A z\). The 2s vectors r,z are linearly independent and each \(\langle e_i,z_i\rangle>0\); rescale to the normalization. Thus the standard finite-dimensional semidefinite duality theorem (strict primal feasibility) applies whenever the supremum is finite. Its dual minimizes \(\eta\) subject to \(\gamma_i\ge0\) and
\[
       \eta R-vv^\top-\sum_i\gamma_i C_i\succeq0 .
 \tag{5}
\]
This is also directly a sufficient bound: pairing (5) with any feasible G gives \(\eta\ge v^\top Gv\). If the primal is finite then the dual minimum is attained, by the strict feasibility just shown.

Put \(\Gamma=\operatorname{diag}(\gamma_i)\) and
\[
                  H_\Gamma\coloneqq(\Gamma A+A^\top\Gamma)/2 .
\]
Expanding (5) gives the block condition
\[
 \begin{pmatrix}
     \eta B-\mu\mu^\top & \mu b^\top-\Gamma/2\\
     b\mu^\top-\Gamma/2 & H_\Gamma-bb^\top
 \end{pmatrix}\succeq0 .
 \tag{6}
\]
A finite bound forces **strict diagonal stability**: there exists positive diagonal \(\Gamma\) with \(H_\Gamma\) positive definite. To see necessity, the diagonal of the bottom block gives \(\gamma_i a_{ii}\ge b_i^2>0\), so every \(\gamma_i>0\). Also \(H_\Gamma\ge bb^\top\). If a nonzero vector u were in its kernel, it would have \(b^\top u=0\) and lie in the bottom block's kernel. Positivity of the whole block then forces the off-diagonal block to kill u. That action is \(-\Gamma u/2\), a contradiction. Conversely if such a positive diagonal exists, scale it until \(H_\Gamma-bb^\top\) is positive definite. For every fixed \(\mu\), a sufficiently large \(\eta\) then gives (6) by Schur complementation. Therefore
\[
 \boxed{\ {\cal K}(\mu)<\infty\ \text{for any/every }\mu
       \quad\Longleftrightarrow\quad
       A\ \text{is strictly diagonally stable}.\ }
 \tag{7}
\]
Here A was assumed B-accretive for the exact realization in (4). Algebraic stability with positive b implies that accretivity but does not imply the strict diagonal stability in (7), as the example below shows.

This condition also guarantees uniqueness of any existent exact stage solution for the general monotone vector class. With homogeneous residual use (2) weighted by the positive \(\Gamma\); strict diagonal stability gives \(\langle e,z\rangle_\Gamma=-\langle A z,z\rangle_\Gamma<0\) unless z=0, and then e=0. No general existence claim for arbitrary nonsmooth nonlinear fields is needed.

## 3. A simple exact diagonal optimization for the best constant correction

When (7) holds we can jointly optimize the dual over \(\mu\). Use a Schur complement on the subtracted outer product in (6), writing the equivalent 3-block condition
\[
 \begin{pmatrix}
  \eta B&-\Gamma/2&\mu\\
  -\Gamma/2&H_\Gamma&-b\\
  \mu^\top&-b^\top&1
 \end{pmatrix}\succeq0.
\]
Every feasible \(\Gamma\) has \(H_\Gamma\succ0\). Eliminate that block. The remaining condition is
\[
 \begin{pmatrix}
 \eta B-\Gamma H_\Gamma^{-1}\Gamma/4&
                  \mu-\Gamma H_\Gamma^{-1}b/2\\
 (\mu-\Gamma H_\Gamma^{-1}b/2)^\top&
                  1-b^\top H_\Gamma^{-1}b
 \end{pmatrix}\succeq0 .
\]
For any fixed \(\Gamma\) this is most easily satisfied by setting
\(\mu=\Gamma H_\Gamma^{-1}b/2\); the remaining two diagonal conditions are necessary for every \(\mu\), and sufficient at this choice. If \(\Gamma=t\Gamma_0\) then \(H_\Gamma=t H_{\Gamma_0}\); the scalar bottom constraint requires \(t\ge b^\top H_{\Gamma_0}^{-1}b\), and the required \(\eta\) is increasing linearly in t. Thus the exact minimax squared radius is
\[
 \boxed{\quad
 \min_\mu{\cal K}(\mu)^2=
 \frac14\inf_{\substack{\Gamma_0>0\ {\rm diagonal}\\
                         H_{\Gamma_0}\succ0}}
     (b^\top H_{\Gamma_0}^{-1}b)\,
     \lambda_{\max}\!\left(
        B^{-1/2}\Gamma_0 H_{\Gamma_0}^{-1}\Gamma_0 B^{-1/2}\right).
 \quad}\tag{8}
\]
The choice depends only on positive diagonal ratios, not their scale; for any minimizing diagonal the corresponding correction is
\(\mu=\Gamma_0 H_{\Gamma_0}^{-1}b/2\). The minimum over \(\mu\) exists: the worst-case norm is finite and Lipschitz in \(\mu\) (its difference is bounded by \(\|\mu-\nu\|_{B^{-1}}\)), and it dominates \(\|\mu\|_{B^{-1}}\) by the choice D_i=0. Strict feasibility gives a dual minimizer at that correction, so the infimum on the right is also attained up to redundant scale. No arbitrary collection of state dimensions or derivative tests is required.

Equation (8) is a more demanding problem-class descriptor than the simple finite scalar-stage hull. It is still a finite mathematical optimization, with an explicit necessary and sufficient existence criterion and exact certificates from (6). It does not assert that the optimization has a unique diagonal/correction, nor that it describes the residuals of a finite-precision implementation.

## 4. An invertible algebraically stable method with an infinite vector monotone response

Take \(s=3\), equal b_i=1/3, and
\[
 A=\frac16\mathbf1\mathbf1^\top+
             \begin{pmatrix}0&0&1\\0&0&2\\-1&-2&0\end{pmatrix}.
 \tag{9}
\]
It is algebraically stable with zero algebraic-stability matrix, consistent, and has order two since \(b^\top A\mathbf1=1/2\). Its clocks are distinct \((3/2,5/2,-5/2)\). Its next bush fails and its determinant is nonzero (in fact \(1/6\)). Its leading two-by-two principal block is the constant matrix 1/6, singular, so no positive diagonal can make the symmetric part strictly positive definite. The scalar heterogeneous theorem still gives a finite residual norm (the singular numerator vanishes); the vector monotone theorem gives infinity.

One can witness this directly with rank-one PSD stage maps, no SDP computation. In two state coordinates set \(r_1=(1,0),\,r_2=(-1,0),\,r_3=0\); their squared B norm is 2/3. Take \(D_3=0\), \(D_1=t v_1 v_1^\top,D_2=t v_2 v_2^\top\), with \(v_1=(1,0),\,v_2=(1,\epsilon)\) and \(t=\epsilon^{-4}\). Write \(z_i=\beta_i v_i\) for i=1,2. The first two stage equations yield
\[
  (\epsilon^4 I+G/6)
        \binom{\beta_1}{\beta_2}=\binom{1}{-1},\qquad
             G=\begin{pmatrix}1&1\\1&1+\epsilon^2\end{pmatrix}.
\]
As \(\epsilon\to0^+\), the exact solution has \(\epsilon^2\beta_2\to-12\), by the two-by-two formula. The second component of \(-\sum b_i z_i\) is \(-\epsilon\beta_2/3\sim4/\epsilon\). Every correction \(\sum\mu_i r_i\) has zero second component, so the response is unbounded for *every* constant correction even with fixed residual norm. Distinct clocks permit the smooth monotone nonautonomous linear realization of Section 1. This demonstrates a real mathematical difference between scalar independent derivatives and noncommuting vector PSD stages, not just a difference in the choice of norm.

## 5. Strict separation already at Radau IIA2

Even when the vector score is finite, it can exceed the scalar heterogeneous minimax. For Radau IIA2 the scalar value squared is \(a^2=52/25\), with unique center \(\mu_s=(9/10,1/2)\). Take nonparallel unit stage directions \(v_1=(1,0),v_2=(3/5,4/5)\), and let both PSD maps \(D_i=t v_i v_i^\top\) become infinitely stiff. The limiting transfer exists: if \(z_i=\beta_i v_i\), then
\(\sum_j a_{ij}(v_i^\top v_j)\beta_j=v_i^\top r_i\).
The two-by-two matrix of this system is
\(\left(\begin{smallmatrix}5/12&-1/20\\9/20&1/4\end{smallmatrix}\right)\), invertible. In the weighted residual norm, the squared dual norm of the second output component at the scalar center is exactly
\[
                              L^2=21472/9025>52/25 .
\]
For example its transfer row (on \(r_{1x},r_{1y},r_{2x},r_{2y}\)) is \((27/38,9/10,-15/38,-1/38)\), and its squared norm uses the inverse stage weights \(4/3,4\). This proves that the scalar optimum is not a vector optimum of the same radius.

There is a quantitative exact lower bound for the vector optimum. Let \(d=\|\mu-\mu_s\|_{B^{-1}}\). The two scalar diameter endpoints force worst scalar squared radius at least \(a^2+d^2\) by their midpoint identity. The displayed vector component response has norm at least \(L-d\) by the triangle inequality. The overall radius is at least
\(\max(\sqrt{a^2+d^2},L-d)\), minimized at \(d=(L^2-a^2)/(2L)>0\). Thus
\[
          \min_\mu {\cal K}(\mu)^2
             \ge a^2+\frac{(L^2-a^2)^2}{4L^2}
             =101223721/48446200>52/25 .
\tag{10}
\]
For a finite upper certificate use \(\Gamma_0=\operatorname{diag}(1,9/50)\) in (8). The corresponding
\(H_{\Gamma_0}=\left(\begin{smallmatrix}5/12&31/1200\\31/1200&9/200\end{smallmatrix}\right)\) is positive definite, \(b^\top H_{\Gamma_0}^{-1}b=60000/26039\), and \(\mu=(19650/26039,10989/26039)^\top\). The exact two-by-two inequality
\[
 \frac{21711}{10000}B-
       \frac14(b^\top H_{\Gamma_0}^{-1}b)
                    \Gamma_0 H_{\Gamma_0}^{-1}\Gamma_0\succeq0
\]
holds by its positive diagonal and determinant. Therefore the vector minimax squared radius lies in \([101223721/48446200,21711/10000]\), strictly above the scalar value 2.08. These are exact bounds, not a claimed exact solution of the diagonal optimization.

The central distinction is between chosen problem classes. Scalar common-generator and heterogeneous diagonal tests can yield finite attractive scores, yet they do not bound arbitrary vector monotone stage residuals without strict diagonal stability. This matters independently of the stage solver's actual error magnitudes.

## 6. A direct strict diagonal certificate for all Gauss and right-Radau collocation

The finiteness criterion does not require a numerical matrix search for these familiar methods. Consider s distinct positive nodes \(c_i\le1\) with strictly positive collocation weights and quadrature exact through degree \(2s-2\), as for Gauss or right Radau IIA. The matrix A integrates the interpolated slope polynomial. Then the positive diagonal choice
\[
               \Gamma\coloneqq \operatorname{diag}(b_i/c_i)
\tag{11}
\]
is strictly diagonally stable.

Indeed identify any stage vector with nodal values of a polynomial f of degree at most s−1, and let \(F(t)=\int_0^t f(u)du\). Its integrated stage vector has nodal values F. Since \(F(0)=0\), the product \(f(t)F(t)/t\) is a polynomial of degree at most \(2s-2\). Exact quadrature and integration by parts give
\[
 f(c)^\top H_\Gamma f(c)
   =\sum_i \frac{b_i f(c_i)F(c_i)}{c_i}
   =\int_0^1 \frac{f(t)F(t)}{t}dt
   =\frac12 F(1)^2+\frac12\int_0^1 [F(t)/t]^2dt>0
\tag{12}
\]
if f is nonzero. The boundary term at zero vanishes because \(F(t)=O(t)\). Thus (11) certifies positive definiteness at every s, without needing the possibly singular B-symmetric part itself to be positive definite. In particular all Gauss and right-Radau methods have finite common **vector monotone** residual minimax for the prescribed B norm.

One scalar in the explicit upper certificate from (8) is even elementary here. Write \(g=F/t\), an arbitrary degree-≤s−1 polynomial as f varies. The form (12) is \(\tfrac12(g(1)^2+\int g^2)\), while the output functional \(b^\top f(c)\) is \(F(1)=g(1)\). Its squared dual norm is
\[
                      b^\top H_\Gamma^{-1}b=\frac{2s^2}{1+s^2}.
\tag{13}
\]
For example use the ordinary endpoint reproducing kernel of squared norm \(s^2\): its endpoint direction is orthogonal to the zero-endpoint subspace and the extra rank-one term changes precisely that direction's norm. This supplies a specified feasible diagonal in (8), not a claim that it optimizes that expression. The certificate uses strictly positive abscissae; it does not directly extend to a zero or negative node by division in (11).

## 7. The Lobatto transition has infinite vector monotone response in all even orders p≥4

This gives a sharp warning about the previously optimized scalar radius. Consider the \(s=N+1\) node family of \`rk-lstable-residual-principal-pareto\` at \(p=2N\), with its paid simplifying stage identity \(C(N)\): integrating any polynomial of degree at most N−1 is exact at its nodes. At the Lobatto transition \(\lambda_L=(2N+1)/N\) its clocks are zero, one, and the N−1 distinct interior roots of \(L_N'\). When N≥2 this matrix is **not strictly diagonally stable**, hence its vector monotone residual supremum (4) is infinite for every constant correction. It still has the finite optimal scalar-negative-axis radius \(\sqrt{N(N+1)}/2\), and is invertible, algebraically stable and L-stable.

The proof uses one simple stage-space witness. Let
\(\pi(t)=t(t-1)L_N'(t)\), and choose any interior Lobatto node a (exists for N≥2). Define the polynomial
\[
                  F(t)=\pi(t)/(t-a),\qquad f(t)=F'(t).
\]
It has degree N, vanishes at zero and one, and vanishes at every node other than a. Its derivative at a is \(\pi''(a)/2=0\), because \(\pi'=N(N+1)L_N\) and \(L_N'(a)=0\). Thus \(f(c_i)F(c_i)=0\) at **every** stage. The nonzero stage vector f(c) has \(A f(c)=F(c)\) by the simplifying stage property \(C(N)\) (and \(F(0)=0\)). Hence for every positive diagonal \(\Gamma\),
\[
                    f(c)^\top H_\Gamma f(c)
                      =\sum_i\gamma_i f(c_i)F(c_i)=0 .
\]
Strict diagonal stability is impossible. This witness applies to any tableau on these distinct Lobatto nodes with C(N), regardless of how its remaining stage-coordinate operator is chosen. It is not a claim that every method attaining the scalar nonnegative-clock radius necessarily has C(N).

In fact deleting the omitted interior node from the stage matrix leaves a singular principal block: f(a)=0 and the integrated vector F(c) vanishes on all retained indices. This singularity is compatible with algebraic stability and cancellation of the scalar subset's numerator, but not with the vector criterion (7).

The smallest example is already the genuine order-four Lobatto-node completion at N=2:
\[
 b^\top=(1/6,2/3,1/6),\qquad
 A=\begin{pmatrix}
 1/6&-1/3&1/6\\
 1/6&5/12&-1/12\\
 1/6&2/3&1/6
 \end{pmatrix}.
\]
Its endpoint principal block is the constant matrix 1/6. The explicit divergent rank-one construction of Section 4, now applied to the two endpoint stages with residuals \((1,0),(-1,0)\) and zero middle residual, has the same two-by-two \(\beta\) equations. The output weights on those two stages are now 1/6 each, so its second output component grows like \(2/\varepsilon\), still unaffected by every constant correction. The clocks are distinct in \([0,1]\), so the smooth monotone time-dependent linear realization is valid. This is an exact test-specific amplification, not an assertion about ordinary solver performance on generic ODEs.

### The neighboring strictly positive-clock family is finite, but diverges at the transition

For the same block-completion family at \(0<\lambda<\lambda_L\), all clocks are strictly positive, and the matrix **is** strictly diagonally stable. To see it, consider \(H_B=(BA+A^\top B)/2\). The completed operator in the B inner product satisfies \(A+A^*-\mathbf1\mathbf1^*=2\alpha P_W\) with \(\alpha>0\), so the kernel of \(H_B\) consists exactly of the vectors of polynomial values f(c) with \(\deg f\le N-1\) and \(\int f=0\). Let \(\Gamma'=B C^{-1}\) with \(C=\operatorname{diag}(c)\); it is positive diagonal. The same integration-by-parts argument as (12) shows \(f(c)^\top H_{\Gamma'} f(c)>0\) on every nonzero vector of that kernel: the primitive F has degree≤N, \(F(0)=F(1)=0\), and the polynomial \(fF/t\) has paid degree≤2N−2. Thus this quadratic form is strictly positive on the kernel of \(H_B\), whether or not it is positive on the entire stage space.

A positive semidefinite form plus a sufficiently small positive multiple of a symmetric form positive on its kernel is positive definite. For example split into the kernel and its orthogonal complement and take the Schur complement: the complement stays positive, while the top kernel block has a positive first-order term and only a quadratic-order cross correction. Hence \(B+\epsilon\Gamma'\) is a strictly diagonally stable positive diagonal for sufficiently small \(\epsilon>0\). This proves finiteness by (7).

As \(\lambda\to\lambda_L\) from below, the vector monotone minimax radius tends to \(+\infty\) for N≥2. Otherwise there is a sequence of bounded radii and corresponding corrections \(\mu\) bounded in the dual B norm (use the zero stage maps); the weights are continuous and strictly positive at the transition, so a subsequence of corrections converges. The distinct simple node roots, quadrature weights and physical matrix are continuous there. For each fixed finite set of PSD stage maps, the stage residual transfer is continuous, since the stage matrix is nonsingular by B-accretivity as shown in Section 1. The limiting correction would therefore have the same finite bound for every such set at the transition, contradicting its infinite score. This proves genuine divergence, not a failure of a particular diagonal certificate.

Thus the scalar common-generator optimum on this family is a singular point for a broader vector monotone problem-class measure. There is no universal ranking without specifying which problem mechanism the error metric is meant to capture. The behavior at exterior-clock parameters beyond the transition is not classified by this argument.

## 8. Exact replay

Run `python -B verify.py` with SymPy 1.14 or compatible. It independently checks the Gram linear-functional and dual block identities, the invertible algebraically stable order-two witness and its exact `4/epsilon` output divergence, the rational Radau IIA2 strict lower and upper certificates (and a finite-map separation), the one-stage formula, and the strict diagonal certificate for Gauss and right Radau in exact polynomial coordinates for s=1 through 12. For the Lobatto transition it checks the rational polynomial root witness for N=2 through 12, 44 positive-clock diagonal certificates (four parameters each), all eight ordinary order-four conditions of the smallest example, its failed next bush and exact `2/epsilon` divergence. A separate proof reader independently audited Sections 1–7, including SDP closure, duality signs, sharp diagonal criterion, exact constants, collocation certificate and transition divergence; all passed. This is written mathematical proof and exact arithmetic replay, not a native Lean formalization.
