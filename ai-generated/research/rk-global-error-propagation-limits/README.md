# Exact limits of tableau-only global error measures

Status: independently peer-audited mathematical theorems and exact replay. These statements distinguish a method's one-step error from its propagation along a particular differential equation. They neither rank practical ODEs nor add manufactured problems to an independent application census.

We work with ordinary real RK tableaux, exact coefficients and exact stage solutions on the local branch. Our autonomous triangular witnesses have uniquely determined stages even for implicit tableaux. All step sizes are positive. The clock variable below is part of the state, with derivative one; its stage values use \(c=A\mathbf1\).

## 1. What local principal defects do determine globally

Let \(\Psi_h\) be an order-at-least-\(p\) RK map and \(\varphi_h\) the exact flow, with \(p\ge1\). Write \(y_n=y(t_n)\) for the exact grid trajectory and \(u_n\) for the numerical one. The exact error recurrence is
\[
 u_{n+1}-y_{n+1}
    =\Psi_{h_n}(u_n)-\Psi_{h_n}(y_n)
          +\underbrace{\Psi_{h_n}(y_n)-y_{n+1}}_{d_n}.
\tag{1}
\]
Thus given Lipschitz bounds \(L_n\) for the numerical step on the relevant states, the norm of the global error is bounded by the sum of the local defect norms \(\|d_j\|\), each multiplied by \(\prod_{k>j}L_k\). Neither the \(d_j\) nor the tableau alone provide these propagation factors.

The principal asymptotic version is equally precise. On a fixed smooth problem and finite interval \([0,T]\), with the solution and nearby stage maps smooth on a compact neighborhood, let
\[
       \Psi_h(v)-\varphi_h(v)=h^{p+1}D_{\mathbf r}(v)+O(h^{p+2}),
\]
where \(\mathbf r=(t!b^\top\Phi_t(A)-1)_{|t|=p+1}\) and \(D_{\mathbf r}\) is its signed contraction with the elementary differentials, using the corresponding tree factorial and symmetry factors. For uniform steps \(h=T/m\),
\[
 h^{-p}(u_m-y(T))\ \longrightarrow\
       E_{\mathbf r}(T)=\int_0^T U(T,t)D_{\mathbf r}(y(t))\,dt ,
\tag{2}
\]
where \(U\) is the transition operator of \(\dot v=f'(y(t))v\). Indeed (1), the local expansion, and a discrete Gronwall estimate first give errors \(O(h^p)\). Taylor expansion of the exact flow in the error, with \(D\varphi_h=I+hf'+O(h^2)\) and \(D^2\varphi_h=O(h)\), then gives for the scaled error
\[
 E_{n+1}=E_n+h f'(y_n)E_n+h D_{\mathbf r}(y_n)+O(h^2).
\]
This converges to the stated inhomogeneous variational solution. In particular (2) is linear in the signed principal residual vector, but the contraction and the transport are problem dependent.

There is an exact global extension of the simultaneous-tree contraction theorem. In its triangular tree witness, every descendant coordinate belonging to a subtree \(v\) of size \(k\le p\) has both exact one-step solution and RK one-step value polynomial in the step length of degree at most \(k\), from *arbitrary* initial coordinates. This follows by induction: the product of child solutions or stage values has degree at most \(k-1\), and the integration or multiplication by the step adds one. Their highest coefficients, independent of initial values, are \(1/v!\) and \(b^\top\Phi_v(A)\), respectively. Since the method pays all lower orders, these polynomials are identical for every descendant.

For a shared root output of size \(p+1\), the same argument shows that the one-step difference is exactly \(h^{p+1}L\mathbf r\), independently of the descendant initial state. The output does not feed any other coordinate. Hence starting on the exact trajectory and using any sequence of steps,
\[
           u_m-y(T)=\left(0,\ \left[\sum_{j=0}^{m-1}h_j^{p+1}\right]
                                         L\mathbf r\right) .
\tag{3}
\]
All descendant coordinates remain exact, and the output errors simply add. Here L is any prescribed matrix, as in the simultaneous contraction construction; no new tree calibration is required.

It follows that universal **principal global** dominance at grade p between two methods of order at least p holds if and only if their grade-\((p+1)\) residual vectors satisfy \(\mathbf r=\lambda\mathbf s\) for some \(|\lambda|\le1\) (with \(\mathbf r=0\) if \(\mathbf s=0\)). Sufficiency is (2). Necessity is (3) for one arbitrary row L: the kernel of \(\mathbf s\)'s contraction must lie in the kernel of \(\mathbf r\)'s, and the bound fixes the scale. The exact opposite rankings for nonparallel vectors therefore extend to every positive multistep schedule on the same triangular families. This is a statement about the principal grade, not a finite-step dominance theorem for collinear vectors.

## 2. Even the entire exact-start local defect sequence cannot bound the finite global error

**Theorem.** For any consistent finite RK tableau there is a fixed uniform step schedule on \([0,1]\) and a family of smooth autonomous three-dimensional ODEs such that:

1. the exact solution is the same for the whole family and lies in a fixed bounded region;
2. the local one-step defects at *every exact grid state* are the same for the whole family (one nonzero defect followed only by zeros);
3. all rooted-tree elementary differential vectors along the exact solution are the same for the whole family;
4. nevertheless the numerical final error is unbounded within the family.

Thus no finite bound depending only on the tableau, the step schedule, the exact trajectory, and even all of these local data can hold without an additional propagation/off-trajectory assumption.

**Choose an effective sampled time.** Group the finitely many abscissae \(c_i\) according to equality modulo the integers. Since \(\sum b_i=1\), one class has nonzero total output weight \(B_\alpha=\sum_{i\in I_\alpha}b_i\). Write its abscissae as \(\alpha+k_i\), where \(0\le\alpha<1\) and \(k_i\) are integers. Choose an integer \(m\ge2\) strictly larger than all these \(k_i\), then choose \(N\) sufficiently large that \(1\le m-k_i\le N-1\) for every member of the class and \(m+\alpha<N\). Take \(h=1/N\) and
\[
                             t_*=h(m+\alpha).
\]
It lies strictly between \(h\) and 1. Among all stage samples \(h(n+c_i)\), \(0\le n<N\), the ones at \(t_*\) are exactly the class members at steps \(n=m-k_i\). None is in the first step. Their total output weight is \(B_\alpha\ne0\).

**Inject one error, then propagate it.** Choose a smooth function \(G\) increasing from zero to one inside a small open subinterval of \((0,h)\) containing none of the finitely many stage samples, with \(G'\) supported there and \(G\) constant before and after. Thus \(G'\) vanishes at every sample. Choose a smooth bump \(\chi\) supported in a small neighborhood of \(t_*\) in \((h,1)\), with \(\chi(t_*)=1\) and zero at all other distinct sampled times. Such intervals and bumps exist because the sample set is finite. For \(M\ge0\) use
\[
             x'=1,\qquad u'=G'(x),\qquad
                      v'=M\chi(x)(u-G(x)),
             \qquad (x,u,v)(0)=(0,0,0).
\tag{4}
\]
The exact solution is \((t,G(t),0)\), independent of M and bounded in \([0,1]\times[0,1]\times\{0\}\).

The clock is exact at every step. Since all sampled slopes of u vanish, its numerical stage and output values on each step equal its input value. On the first step starting at the exact state, all sampled \(\chi\)'s vanish, so the local defect is \((0,-1,0)\). At every later exact grid state u is 1. Whenever \(\chi\) is sampled nonzero, its argument is \(t_*>h\) and \(G(t_*)=1\), so the v slope vanishes as well. All later exact-start defects are zero.

On the actual numerical trajectory, u instead stays zero. The only nonzero v slopes are at the sampled copies of \(t_*\), and their total weighted contribution is \(-Mh B_\alpha\). Therefore the exact final error is
\[
                           (0,-1,-Mh B_\alpha),
\tag{5}
\]
which is unbounded as M increases. The injected defect can also be made any fixed arbitrarily small nonzero magnitude by scaling G.

Finally all elementary differentials on the exact trajectory are independent of M. At any exact point either \(\chi\) vanishes identically near its clock coordinate, or \(G=1\) near that coordinate, because the two supports have a positive gap. In the former case all derivatives of the last equation vanish there. In the latter case \(u'=0\) locally and the last equation is \(M\chi(x)(u-1)\). Inductively every elementary differential has zero u and v components there: all pure x derivatives of the last equation vanish at u=1, and every child differential has zero u component. The first equation is constant. Thus the extra equation contributes no elementary differential at any grade on the exact trajectory. This proves point 3 as well as the finite-step claim.

For rational tableaux the same fixed-step identities admit an entirely polynomial rational-coefficient witness: prescribe G's values on the grid nodes and at \(t_*\), and prescribe its derivative to be zero at every sample, by Hermite interpolation. Use the cardinal polynomial of \(t_*\) on the sample set for \(\chi\). This gives exactly (5) and the same defect sequence; the smooth separated-support construction is what also proves equality of the complete local elementary-differential fields.

## 3. Propagation can reverse the ranking of two methods with identical R

The preceding theorem concerned one method. There is also a direct comparison of classical RK4 and the 3/8 rule, both of order four and with the same stability polynomial, without changing coordinates or norms.

Take two steps of length one, and use the exact smooth paths \(G_u,G_w\) supported in \((0,1)\), with derivatives on the union of the two methods' stage samples all zero except
\[
                       G_u'(1/2)=3/2,\qquad
                       G_w'(1/3)=16/3 .
\]
These exist by taking \((x-a)\) times a sufficiently small bump equal to one at the desired node, with the stated scalar factor. Their exact values at times zero, one and two are zero. Choose \(\chi\) supported strictly inside \((1,2)\) near \(3/2\), equal to one there and zero at the other sampled times. Use the autonomous system
\[
 x'=1,\quad u'=G_u'(x),\quad w'=G_w'(x),\quad
                         v'=M\chi(x)(u-G_u(x)).
\tag{6}
\]
The exact trajectory is \((t,G_u(t),G_w(t),0)\), independent of M. The same separated-support argument as for (4) shows all its elementary differentials are independent of M.

Classical RK4's aggregate weight at its midpoint is \(2/3\); the 3/8 rule's weight at one third is \(3/8\). Therefore their exact-start defects on the first step, in the last three components \((u,w,v)\), are
\[
          (1,0,0)\quad\text{and}\quad(0,2,0),
\]
respectively. On the second step both exact-start defects are zero. The RK4 method has strictly smaller first-step norm and ties on the other one, for every M. Yet the final errors are exactly
\[
          (1,0,2M/3)\quad\text{and}\quad(0,2,0).
\tag{7}
\]
Only RK4 retains the u error, and its second-step midpoint contribution to v has weight \(2/3\). For \(M=0\) the final RK4 norm is 1 versus 2; for \(M=3\) it is \(\sqrt5\) versus 2. Thus the final ranking reverses while the entire exact-start local error history of each method, the exact trajectory, all local elementary differentials, the coordinate norm, and both stability polynomials are unchanged.

This is deliberately a manufactured finite-step propagation test, not a claim that local asymptotic order fails for a fixed smooth problem. Exact polynomial versions of (6) are obtained by the same Hermite and cardinal interpolation as in Section 2; only their finite-step assertions are used in the replay.

## 4. The asymptotic global error constant itself can be arbitrarily amplified

The previous examples used a fixed finite grid. We now show that even at a method's actual order p its asymptotic global error constant cannot be bounded by its complete local principal error field, or even by all elementary differentials along the exact trajectory.

**Theorem.** For every genuinely order-p RK method (one nonzero grade-\((p+1)\) residual suffices), there is a family of smooth autonomous triangular problems on a fixed finite time interval with common exact trajectory and identical complete elementary-differential fields there, for which the coefficient \(E_{\mathbf r}(T)\) of global error in (2) is unbounded.

Choose a rooted tree \(\tau\) of order \(p+1\) with \(r_\tau\ne0\). As in the simultaneous contraction construction, use its nonroot descendants with triangular equations \(y_v'=\prod_{w\text{ child of }v} y_w\). Add the clock x, and initialize each descendant on the shifted exact trajectory
\[
                   x(t)=t,\qquad
                   y_v(t)=\frac{(t+s)^{|t_v|}}{t_v!},
                              \quad s=1 .
\]
It is exact at every grid endpoint by the polynomial argument in Section 1. The new root output has equation
\[
                    z'=\kappa(x)\tau!\prod_{w\text{ root child of }\tau}y_w,
                    \qquad z(0)=0 ,
\tag{8}
\]
where \(\kappa\) is smooth and zero on a neighborhood of and beyond a chosen \(T_0>0\). It will be selected to leave a nonzero accumulated principal error in z before this output is frozen.

For a step beginning at exact time \(t_0\), put \(\vartheta=t_0+s\). Each descendant stage value is a homogeneous polynomial in \((\vartheta,h)\) of degree equal to its subtree size, by induction in the stage recursion. Consequently the normalized stage root slope before multiplication by \(\kappa\) has the form
\[
             \tau!\prod_w Y_{w,i}
                  =\sum_{j=0}^p a_{ij}\vartheta^{p-j}h^j,
                         \qquad a_{i,p}=\tau!\Phi_\tau(A)_i .
\]
The exact normalized root slope at time \(t_0+u\) is \((p+1)(\vartheta+u)^p\). Taylor expansion of \(\kappa(t_0+c_i h)\) in the numerical step and of \(\kappa(t_0+u)\) in the exact integral therefore gives the principal local scalar defect
\[
 \begin{split}
 D_z(t_0)&=\sum_{k=0}^p \gamma_k(t_0+s)^k \kappa^{(k)}(t_0),\\
 \gamma_k&=\frac{\sum_i b_i c_i^k a_{i,p-k}-\binom pk}{k!},
                           \qquad \gamma_0=r_\tau\ne0 .
 \end{split}
\tag{9}
\]
All lower powers of h are paid by ordinary order p in this autonomous augmented system.

We need \(\int_0^{T_0}D_z\ne0\), not merely a nonzero pointwise defect. This is always possible, even if the derivative terms of (9) cancel the integral of the zeroth term for interior bumps. Put \(C=\sum_{k=0}^p(-1)^k k!\gamma_k\). If \(C\ne0\), choose a smooth nonnegative bump \(\kappa\) compactly supported inside \((0,T_0)\) with nonzero integral. Repeated integration by parts in (9) gives \(\int D_z=C\int\kappa\ne0\).

If \(C=0\), let K be the largest index with \(\gamma_K\ne0\); since \(\gamma_0\ne0\) we have \(K\ge1\). Choose \(\kappa\) equal to \(t^{K-1}/(K-1)!\) near zero and smoothly zero before \(T_0\), e.g. multiply that polynomial by a smooth cutoff equal to one near zero. Repeated integration by parts has the same bulk term \(C\int\kappa=0\). Every boundary term at \(T_0\) vanishes. At zero all terms vanish except the first boundary term from \(k=K\), since the lower derivatives of \(\kappa\) are zero there. The remaining value is \(-\gamma_K s^K\ne0\). This proves the required choice in both cases.

The true z trajectory is the smooth function
\[
                         Z(t)=\int_0^t (p+1)\kappa(u)(u+s)^p\,du .
\]
It is constant after \(T_0\). At the final time, the leading global z error is the nonzero scalar \(I=\int_0^{T_0}D_z(t)\,dt\): the descendants and clock remain exact, and the root errors add independently of z. Equivalently this follows from (2). In particular the leading z error persists after the root equation is frozen.

Now choose a nonnegative smooth bump \(\chi\) supported in a later interval separated by a positive gap from the support of \(\kappa\), and with positive integral. Add a last state coordinate
\[
                            v'=M\chi(x)(z-Z(x)),\qquad v(0)=0 .
\tag{10}
\]
The exact solution is unchanged, with v=0. On it, every elementary differential of the last equation is zero: where \(\chi\) is supported, the z equation is locally identically zero and Z is constant, and all derivatives of (10) in directions not containing z vanish at the exact z value. Induction gives zero z components of child elementary differentials there. Elsewhere \(\chi\) is locally zero. All other elementary differentials are independent of M. This is the same precise separated-support mechanism as in Section 2, despite the still-evolving exact descendants.

Nevertheless the variational equation in the support of \(\chi\) transports the existing scaled z error I into v by the coefficient \(M\chi(t)\). Its local principal defect is zero, so (2) gives final leading v error
\[
                              M I\int_0^T\chi(t)\,dt .
\tag{11}
\]
It is unbounded. One can also see this directly in the numerical steps: once h is sufficiently small compared to the support gap and the finite abscissae, every step sampling \(\chi\) has all root slopes zero, so its z stage values carry exactly the accumulated endpoint error. The last-coordinate error is then that retained error times \(M\) times the composite quadrature of \(\chi\), which tends to its positive integral. This does not require changing step size with M in the asymptotic assertion: for each fixed M the usual limit \(h\to0\) holds, and its coefficient varies without bound as M increases.

All these problems are smooth, with exact triangular trajectories bounded on the chosen finite interval independently of M. Their derivatives in directions away from that trajectory need not be bounded uniformly in M; indeed it is precisely the missing propagation control. Finite consistent RK tableaux always have some failed formal order (their rational scalar stability function cannot equal the exponential to all grades), so the theorem applies at their actual finite order.

## 5. Exact replay and interpretation

Run `node verify.js`; the expected exact JSON receipt is included. The repeated triangular contraction passed 4,304 descendant endpoint and 312 shared-output checks across thirteen explicit and implicit tableaux and three positive step schedules. The fixed-grid Hermite construction passed 201 interpolation identities, 99 exact-start defect checks and 24 final error checks on eight tableaux, including a signed exterior/negative-clock control whose clock group with total zero is skipped. The same-stability-polynomial RK4/3/8 reversal passed sixteen local and eight final checks, including the exact squared-norm crossover.

The principal cutoff proof was replayed using homogeneous rational stage polynomials for all 106 nonzero principal tree defects of the tested tableaux (orders one through six). There are 55 nonzero-bulk and 51 pure boundary-jet cases. All 212 coefficient/integral checks and 722 independent direct local polynomial-step coefficient checks passed. The finite-degree cutoff polynomials in this replay have the needed endpoint derivative conditions; this validates the exact algebra of (9), not a numerical approximation to the smooth cutoff theorem.

The conclusions do not make local-error measures useless. They show exactly what additional information is required for cumulative error: problem-dependent transport, or assumptions controlling it (and a specification of how local defects are measured). No finite bound based only on a tableau and the local exact-trajectory data in these theorems is possible. The empirical goal of finding a small informative scorecard for realistically distributed problems remains distinct.
