# Sharp order-dependent residual minimax and principal-error tradeoff for L-stable RK

Status: independently audited all-order written theorem, with exact constructive certificates. The specified residual is a **stage-value residual** measured in the quadrature-weighted Euclidean norm of positive output weights. The minimax is over constant output corrections on the negative real axis, as in `rk-implicit-stage-residual-minimax`. The principal error is the unscaled/relative rooted-tree discrepancy. This is not a universal practical method ranking or complex-half-plane minimax.

## 1. Exact sharp frontier at every even order

For real RK tableaux with invertible A, strictly positive weights, algebraic stability and L-stability, define
\[
 {\cal R}(A,b)\coloneqq
        \min_\mu\sup_{x\ge0}
  \|{-x}b^\top(I+xA)^{-1}+\mu^\top\|_{B^{-1}},
       \qquad B=\operatorname{diag}(b).
 \tag{1}
\]
The preceding theorem gives \({\cal R}=\tfrac12\|\ell^\top\|_{B^{-1}}\) with \(\ell^\top=b^\top A^{-1}\), attained by the unique correction \(\mu=\ell/2\). L-stability and invertible A imply \(\ell^\top\mathbf1=1\).

For exact ordinary order p also define the unscaled principal maximum
\[
     \delta(A,b)\coloneqq\max_{|t|=p+1}
             |t!\,b^\top\Phi_t(A)-1| .
 \tag{2}
\]
The conventional normalization dividing elementary-weight differences by a tree symmetry factor is not used in this maximization.

**Theorem.** With no stage-count restriction, put \(N=\lfloor(p-1)/2\rfloor+1\). The infimum of (1) is \(N/2\). If \(p=2N-1\) it is attained by Radau IIA. If \(p=2N\) it is not attained. In the even case write \(C_N=\binom{2N}{N}\). For **every** \(d>0\) the sharp *minimum* over exact order-\(2N\) methods with \(\delta\le d\) is
\[
 \boxed{\qquad
   {\cal R}_{2N,\ \delta\le d}
     =\frac12\sqrt{N^2+\frac{2N+1}{1+C_N d}} .
 \qquad}\tag{3}
\]
It is attained with exactly \(N+1\) stages, stiff accuracy, and \(\delta=d\).

In the subclass of stiffly accurate methods with **nonnegative abscissae**, the corresponding even-order minimum is
\[
 \boxed{\qquad
 {\cal R}_{2N,\ \delta\le d,\ c\ge0}
 =\frac12\sqrt{\max\left\{N(N+1),\
               N^2+\frac{2N+1}{1+C_N d}\right\}} .
 \qquad}\tag{4}
\]
It is attained with abscissae in \([0,1]\). The transition is at \(d_0=(N+1)/(N C_N)\). This concerns abscissae, not nonnegative coefficients of A. The unrestricted nonnegative-clock/stiffly accurate minimum, without a principal bound, is \(\sqrt{N(N+1)}/2\) in even order and remains \(N/2\) in odd order.

The proof has two parts. First we strengthen the rooted-tree Gram lower bound by using algebraic stability to relate one crucial principal defect to the tall chain's defect. Then we construct algebraically stable stiffly accurate methods from a one-parameter family of positive quadratures that achieves the entire frontier.

## 2. A forced identity between two principal defects

The paid-tree Gram theorem of the preceding packet gives the lower \(\|\ell^\top\|_{B^{-1}}\ge N\) for any L-stable method with positive weights and invertible A. In even order \(p=2N\) it gives the strictly stronger bound
\[
 \|\ell^\top\|_{B^{-1}}^2
             \ge N^2+\frac{2N+1}{1+C_N^2 r_*},
 \tag{5}
\]
where \(r_*=(2N+1)(N!)^2 b^\top(A^N\mathbf1)^{\odot2}-1\) is the unscaled defect of the tree with two N-vertex chains below its root. The denominator is strictly positive by the same Gram projection: the orthogonal residual vector of the new chain has nonzero reconstruction value in the L-stable case. For every finite tableau (5) is strict relative to \(N^2\).

To express this lower bound using the principal maximum (2), use the stage-space inner product with B and write \(A^*\) for the adjoint in this inner product. Let \(e_j=j!A^j\mathbf1\) and \(M=A+A^*-\mathbf1\mathbf1^*\succeq0\). For each \(0\le j<N\), all needed rooted-sum pairings are paid, in particular
\[
 \langle e_j,Ae_j\rangle=
           \frac1{(j+1)(2j+2)},\qquad
 \langle\mathbf1,e_j\rangle=\frac1{j+1}.
\]
Thus \(\langle e_j,Me_j\rangle=0\), and positivity gives \(Me_j=0\). As \(Ae_j=e_{j+1}/(j+1)\), we obtain the exact adjoint integration identities
\[
                  A^*e_j=\frac{\mathbf1-e_{j+1}}{j+1}
                          \quad(0\le j<N).
 \tag{6}
\]
They require no stage-order assumption. Iterating (6) up to N times is the same coefficient recurrence as applying the polynomial integration operator \(P\mapsto\int_t^1 P(u)du\) to 1, with \(t^j\) identified with \(e_j\). Therefore
\[
            (A^*)^N\mathbf1=\frac1{N!}
                         \sum_{j=0}^N(-1)^j\binom Nj e_j .
\]
The elementary weight of the principal tall chain is
\[
 b^\top A^{2N}\mathbf1
  =\langle (A^*)^N\mathbf1,A^N\mathbf1\rangle
  =\frac1{(N!)^2}\sum_{j=0}^N(-1)^j\binom Nj
                                    \langle e_j,e_N\rangle .
\]
For \(j<N\) the pairing is the paid \(1/(N+j+1)\); at \(j=N\) it is \((1+r_*)/(2N+1)\). The ideal polynomial sum equals
\(\int_0^1 t^N(1-t)^N dt/(N!)^2=1/(2N+1)!\), by elementary beta integration. Hence the exact identity
\[
        \boxed{\quad r_{\rm tall}=(-1)^N C_N r_*\quad}
 \tag{7}
\]
holds for every positive-weight algebraically stable method of even order \(2N\). In conventional principal coefficients these two defects differ by the signed factor \(2(-1)^N\), since the two-chain tree has symmetry factor two. Equation (7) itself does not require L-stability.

It follows that \(r_*\le \delta/C_N\), so (5) gives
\(\|\ell^\top\|^2_{B^{-1}}\ge N^2+(2N+1)/(1+C_N\delta)\). This proves the lower bound in (3). It is strictly larger than the order-only floor for finite \(\delta\); letting \(\delta\to\infty\) is the only way to approach that floor from even order.

For (4), stiff accuracy gives \(\ell^\top=\mathbf e_s^\top\) and \(c_s=b^\top\mathbf1=1\). When all clocks are nonnegative, apply the paid quadrature to the polynomial
\[
               t\left[\frac{L_N'(t)}{L_N'(1)}\right]^2
\]
of degree \(2N-1\), nonnegative on \([0,\infty)\). Here \(L_N\) is the shifted Legendre polynomial. Its term at the last stage is \(b_s\), so \(b_s\) is at most the integral. The Lobatto quadrature with nodes zero, one and the N−1 roots of \(L_N'\) is exact through degree \(2N-1\); this polynomial vanishes there except at one, whose weight is \(1/[N(N+1)]\) (as derived in the explicit-first residual packet). Therefore
\[
             \|\ell^\top\|_{B^{-1}}^2=1/b_s\ge N(N+1).
 \tag{8}
\]
Together with (5)–(7) this establishes the additional lower bound. We next give a single construction attaining both respective bounds.

## 3. A positive quadrature can be completed to a stiffly accurate algebraically stable RK method

Suppose \(b_i>0\), the s distinct real nodes \(c_i\) include \(c_s=1\), \(s\ge N+1\), and the quadrature is exact for degrees at most \(2N-1\). The nodes need not lie in \([0,1]\). We will construct a real RK matrix with these nodes and weights, invertible, stiffly accurate, L-stable, algebraically stable, and ordinary order at least \(2N\).

Use the stage Hilbert space with inner product \(\langle v,w\rangle=v^\top B w\). Let V be the subspace of evaluations of polynomials of degree at most \(N-1\) on the nodes, and W its orthogonal complement. Write \(P_V,P_W\) for orthogonal projections, and let \(\mathcal I:V\to\mathbb R^s\) map a polynomial p to the evaluations of \(\int_0^t p(u)du\). This is well-defined because the nodes are distinct and there are more than N. Put
\[
        T\coloneqq P_V\mathcal I,\qquad
        C\coloneqq P_W\mathcal I .
\]
The letter C in this construction denotes a cross-block operator, not the diagonal matrix of abscissae. Adjoints use the stage inner product. For u,v in V, the sum of the two cross pairings \(\langle u,\mathcal I v\rangle+\langle\mathcal I u,v\rangle\) is the integral of the derivative of the product of the two primitives: quadrature is exact since its degree is at most \(2N-1\). Thus
\[
                   T+T^*=\mathbf1\mathbf1^*
                         \quad\text{on V},
 \tag{3}
\]
where \(\mathbf1^* v=\langle\mathbf1,v\rangle=b^\top v\).

A compatible algebraically stable extension must keep A equal to \(\mathcal I\) on V. The natural block form is therefore
\[
                 A=\begin{pmatrix}T&-C^*\\ C&D\end{pmatrix}
                         \quad\text{on }V\oplus W ,
 \tag{4}
\]
with D+D* positive semidefinite on W. We choose D to impose stiff accuracy as well.

Let \(k=\mathbf e_s/b_s\) be the Riesz vector of evaluation at the last stage, and split it into \(k_V+w\) with \(k_V=P_V k,\ w=P_W k\). We have \(w\ne0\): otherwise a polynomial of degree at most \(N-1\), zero at the at least N other distinct nodes, would equal the nonzero vector k. For \(v\in V\), \(\langle k,\mathcal I v\rangle\) is the integral of v on \([0,1]\), hence equals \(\langle\mathbf1,v\rangle\). In particular \(\langle\mathbf1,k_V\rangle=1\), so (3) gives the crucial positive pairing
\[
  \langle w,C k_V\rangle
      =\langle k,\mathcal I k_V\rangle
                    -\langle k_V,T k_V\rangle
      =1-\tfrac12=\tfrac12 .
 \tag{5}
\]
Put \(u=C k_V,\ \alpha=1/(2\|w\|^2)>0,\ v=u-\alpha w\), where v is orthogonal to w by (5). Define the skew-adjoint operator on W
\[
       Sx\coloneqq\frac{\langle w,x\rangle v-\langle v,x\rangle w}
                              {\|w\|^2},
       \qquad D^*\coloneqq\alpha I_W+S .
 \tag{6}
\]
It satisfies \(D^*w=u,\ D+D^*=2\alpha I_W\). Use this D in (4).

Now \(A^*k=\mathbf1\): its V component acts against any v in V as \(\langle k,\mathcal I v\rangle=\langle\mathbf1,v\rangle\); its W component is \(-C k_V+D^*w=0\). This is exactly stiff accuracy \(\mathbf e_s^\top A=b^\top\). Equations (3)–(6) also give
\[
 A+A^*-\mathbf1\mathbf1^*=2\alpha P_W\succeq0 .
 \tag{7}
\]
In ordinary matrix coordinates this is the algebraic-stability matrix \(BA+A^\top B-bb^\top\) after multiplying the left side by B. In particular the method is algebraically stable, and B-accretive.

The integration on V gives \(A\mathbf1=c\) and the simplifying stage conditions \(A c^{\odot j}=c^{\odot(j+1)}/(j+1)\) for \(0\le j<N\). On V the algebraic stability matrix in (7) vanishes, so
\[
        A^*c^{\odot j}=(\mathbf1-c^{\odot(j+1)})/(j+1)
                   \quad(0\le j<N).
 \tag{8}
\]
This is the usual adjoint simplifying condition at these grades. These two identities and the prescribed quadrature give order at least \(2N\) directly. For a tree with total size at most \(2N\), if each root child has size at most N, all its stage extensions are exact monomials in the clocks, and the quadrature pays the elementary weight. Otherwise there is one heavy root child v of size \(>N\); let the light siblings' total size be d, so \(d+1\le N-1\). Apply (8) to the remaining extension of v, obtaining the difference of elementary weights of v and v with \(d+1\) extra root leaves, multiplied by \(1/(d+1)\) and the light siblings' reciprocal tree factorials. Induction on total size and, at the same size, the largest root-child size gives the exact factorial target, since the second tree has the same total size t but factorial \(t\,v!/|v|\). Thus all order-\(\le2N\) conditions hold. If the degree-\(2N\) quadrature moment fails, the next bush condition fails, so the order is exact.

For completeness the construction has no stage resolvent poles in the closed left half-plane. Every complex eigenvector \(Az=\lambda z\) obeys
\[
  2\operatorname{Re}\lambda\,\|z\|_B^2
                  =|\langle\mathbf1,z\rangle|^2
                                      +2\alpha\|P_Wz\|^2 .
\]
If \(\operatorname{Re}\lambda=0\), then z belongs to the complexified V. The eigenvalue equation says that the primitive of a polynomial of degree at most \(N-1\) equals \(\lambda\) times that polynomial at all s nodes. Both have degree at most N, so this is a polynomial identity, impossible for a nonzero polynomial by its leading degree. Negative real parts are also impossible. Hence all eigenvalues have strictly positive real parts, in particular A is invertible.

For a scalar step with parameter \(z\) in the closed left half-plane and initial value 1, its exact stage vector \(Y=(I-zA)^{-1}\mathbf1\) exists. Direct expansion of the weighted output and stage equations gives
\[
 |R(z)|^2-1
   =2\operatorname{Re}z\,Y^*BY
              -|z|^2Y^*(BA+A^\top B-bb^\top)Y\le0 .
\]
Stiff accuracy and invertibility give \(R_\infty=0\). Thus the method is L-stable. Its residual objective (1) is exactly \(1/(2\sqrt{b_s})\). This completes the construction from an arbitrary quadrature satisfying the stated guards.

## 4. One positive quasi-Radau family attains every even-order tradeoff point

Let \(P_j\) be the monic orthogonal polynomial of degree j for the positive weight \(1-t\) on \([0,1]\). Its coefficients are determined by a positive definite rational Gram system; all its roots are simple and in \((0,1)\) by the sign-change argument for orthogonality. For any \(\tau>0\) put
\[
                    Q_\tau(t)\coloneqq P_N(t)+\tau P_{N-1}(t).
 \tag{9}
\]
Its orthogonality to degrees at most \(N-2\) implies at least \(N-1\) interior sign changes: otherwise multiplying by the product of the sign-change factors would give a nonzero one-signed pairing with a lower-degree polynomial. Those roots must be simple by the degree bound. The remaining single root is real and distinct (a repeated sign-changing root would require two extra degrees). Also \(Q_\tau(1)>0\) because both monic orthogonal polynomials are positive at one. The N roots together with the distinct endpoint one therefore give \(N+1\) distinct real nodes. For N=1 the same conclusion follows directly from the linear polynomial. Use their exact Lagrange integration weights, initially without assuming their signs.

This quadrature \(\mathcal Q_\tau\) is exact through degree \(2N-1\): divide by the node polynomial \((t-1)Q_\tau(t)\) and use the orthogonality to degrees at most \(N-2\). Its next moment has an explicit strictly positive excess. Division of \(t^{2N}\) by the monic node polynomial has a monic quotient of degree \(N-1\), so
\[
 \begin{split}
 E_\tau&\coloneqq \mathcal Q_\tau(t^{2N})-\frac1{2N+1}\\
       &=\tau\int_0^1(1-t)P_{N-1}(t)^2dt>0 .
 \end{split}\tag{10}
\]
Here the \(P_N\) term pairs to zero against the quotient, and the quotient minus \(P_{N-1}\) has lower degree and pairs to zero as well. This gives positivity of **every** quadrature weight without a location assumption on the exterior node: in the polynomial space of degree at most N the quadrature Gram is the positive Hilbert Gram plus the positive rank-one correction \(E_\tau\) on its highest-degree diagonal entry. It is positive definite. Apply it to the square of each nonzero Lagrange polynomial (degree N); its quadrature is exactly that node's weight, so each is strictly positive.

Apply the completion theorem from Section 3 to this quadrature. It gives an invertible, stiffly accurate, algebraically stable, L-stable \(N+1\)-stage tableau, with all stage and adjoint simplifying identities through k=N. The order is exactly \(2N\), since the next degree-\(2N\) moment fails by (10). The first N+1 chain vectors \(e_j=j!A^j\mathbf1=c^{\odot j}\), \(0\le j\le N\), span by the distinct nodes. Consequently the projection bound (5) is equality and
\[
    r_*=(2N+1)E_\tau>0,\qquad
    \|\ell^\top\|_{B^{-1}}^2
                  =N^2+\frac{2N+1}{1+C_N^2 r_*}.
 \tag{11}
\]

It remains to make sure that the *maximum* unscaled principal discrepancy of this construction really is the one required for equality in (3). For a principal tree t of total size \(m=2N+1\), if every root child has size at most N, the stage simplifying identities give \(\Phi_t=(m/t!)c^{\odot(m-1)}\), so its relative residual is exactly \(r_*\). Otherwise there is one heavy child v of size \(k>N\), with light siblings of total size \(m-1-k\). Put \(d'=m-k\), so \(1\le d'\le N\). The adjoint simplifying identity through k=N gives the difference of the elementary weight of v and that of v with \(d'\) extra root leaves, multiplied by \(1/d'\) and the reciprocal factorials of the light siblings. The smaller tree v is paid; the extended tree \(v'\) has size m and factorial \(m v!/k\). Multiplying by the factorial of t gives the exact signed relation
\[
                     r_t=-\frac{k}{m-k}\,r_{v'} .
 \tag{12}
\]
The largest root-child size has strictly decreased. Iterating (12) ends in a monomial tree with residual \(r_*\). Every factor in absolute value is \(k/(m-k)>1\), with strictly decreasing integers \(k\in\{N+1,\ldots,2N\}\). Hence the product is at most their entire product \(C_N\). The tall-chain identity (7) attains this product. Therefore
\[
                   \delta(A,b)=C_N r_* .
 \tag{13}
\]
All claims here are for **unscaled** discrepancies; no equality for a different normalization is implicitly asserted.

Given any prescribed bound \(d>0\), choose the unique positive \(\tau\) in (10) making \(C_N(2N+1)E_\tau=d\). Then (11)–(13) attain (3) with \(\delta=d\). This also proves the order-only infimum \(N/2\) by letting \(\tau\to\infty\), which cannot be attained by (5). It illustrates exactly how the growing principal defect makes the residual norm approach its floor.

### Clocks in the unit interval and the transition point

At \(\tau=0\) all roots of (9) are strictly interior. Since the monic orthogonal polynomials have opposite signs at zero, there is a unique positive \(\tau_0=-P_N(0)/P_{N-1}(0)\) at which \(Q_\tau(0)=0\). All roots of (9) remain simple and real for nonnegative \(\tau\), and \(Q_\tau(1)>0\); by continuity none can leave \((0,1)\) before that first zero at zero. Thus for \(0<\tau\le\tau_0\) all nodes lie in \([0,1]\). At \(\tau_0\) the quotient \(Q_{\tau_0}(t)/t\) is monic of degree N−1 orthogonal for the weight \(t(1-t)\) to degree≤N−2. It is proportional to \(L_N'\) (integrate by parts against \(L_N\)). This is precisely the Lobatto quadrature from the proof of (8).

The corresponding endpoint mass is \(1/[N(N+1)]\), so evaluating the equality (11) shows that
\[
             r_{*,0}=\frac{N+1}{N C_N^2},\qquad
             \delta_0=\frac{N+1}{N C_N}.
 \tag{14}
\]
For \(0<d\le\delta_0\), the chosen \(\tau\) for (3) is at most \(\tau_0\), and the same equality is attained with clocks in \([0,1]\). For \(d\ge\delta_0\), simply use \(\tau_0\): it satisfies \(\delta\le d\) and attains the lower (8). These are exactly the two portions of (4). The method matrix supplied by Section 3 at the Lobatto quadrature is invertible and algebraically stable, not the singular collocation matrix of Lobatto IIIA.

## 5. Odd-order attainment

For odd order \(2N-1\) use the right-Radau nodes: the roots of the monic degree-\((N-1)\) polynomial \(P_{N-1}\) from Section 4 and the endpoint one. Their positive quadrature is exact through degree \(2N-2\), by dividing by \((t-1)P_{N-1}\). Positivity follows from the isolating polynomials \(P_{N-1}^2\) at one and \((1-t)(P_{N-1}/(t-r))^2\) at the interior roots. The last weight is exactly \(1/N^2\), by the following endpoint-kernel argument: \(P_{N-1}\) is proportional to \(k_1(t)=\sum_{j=0}^{N-1}(2j+1)L_j(t)\), since \(\int k_1(t)(1-t)u(t)dt=((1-t)u)(1)=0\) for \(\deg u\le N-2\). Its squared integral norm and value at one are both \(N^2\). The collocation matrix integrates their Lagrange polynomials. It satisfies the corresponding stage identities through k=N and adjoint identity through k=N−1 by exact quadrature and interchanging integrals. The same tree induction as in Section 3 proves order \(2N-1\) (with the trivial small N cases included); the next bush fails because \((1-t)P_{N-1}^2\) vanishes on the nodes and has strictly positive integral. Its leading coefficient is negative, so the quadrature error on the degree-\((2N-1)\) monomial is strictly positive, call it E.

For any polynomial g of degree at most \(N-1\), with primitive G, the algebraic-stability form is \(2\mathcal Q(gG)-G(1)^2\). All degrees except \(2N-1\) are paid; if a is the top coefficient of g, this form equals \(2E a^2/N\ge0\). The same calculation for complex g uses \(|a|^2\) and the real part of the pairing. If an eigenvalue had zero real part, the energy identity would force both the integral of g and its top coefficient to be zero. The primitive then has degree at most \(N-1\), so the eigenvalue equation is already a polynomial identity on N distinct nodes, again impossible for nonzero g. For N=1 the vanishing top coefficient alone suffices. All eigenvalues are in the open right half-plane. The matrix is stiffly accurate by collocation at one and hence L-stable by the same scalar energy identity. This establishes the odd-order minimizer (the usual Radau IIA tableau) directly.


This completes the odd-order minimizer and all sharp claims. In the even family every principal and residual statement is exact; approaching the unrestricted order-only floor at even order deliberately allows a divergent principal defect and, eventually, a negative clock. Nothing here asserts that the constructed extrema minimize actual ODE-solve error, which also includes stage-solver, output, coefficient and propagation channels.

## 6. Exact replay

Run `python -B verify.py` with SymPy 1.14 or compatible. All quadrature moments and stage-space matrices are constructed in rational polynomial coefficient coordinates, with no approximation of individual algebraic nodes. For N=1 through 12 the replay checks four even-order frontier points each (d/d0=1/4,1,4,2^20), exact Sturm counts relative to the clock transition, the block completion, endpoint norm, principal tall relation and all rational matrix conditions. It also checks twelve odd right-Radau quadratures and matrices, and five mixtures of distinct even quadratures sharing the endpoint, whose larger complement W tests the nonzero skew block in the general completion. The script independently enumerates 2,347 paid tree conditions and 3,222 principal residuals in its smaller-size cases, verifying the actual maximum. The all-order proof is the written argument, independently audited in Sections 1–5; the exact finite replay is not a native Lean proof.
