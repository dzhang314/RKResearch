# Mixed-count disjoint \((2,1)\): arithmetic/star and star/A2 excluded

Use the [regular mixed-count disjoint chart](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md) over a characteristic-zero field. Keep the proved \(\lambda\ne1,\Delta\ne0\) and [noncentral, non-antipodal D guards](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-odd-boundary/README.md). This packet treats exactly two remaining actual law pairs: arithmetic S,D,D against reverse star; and star S,D,D against reverse A2. No sign hypothesis or physical row permutation is used.

## Paid quadratic without the singleton curvature

In the original diagonal-one \(y\)-axis, let \(D_F(y)\) be the quadratic paid by \(2L_4(0)\) at \(0\) and \(L_4(p)/f_p,L_4(q)/f_q\) at the two actual forward D labels. Write \(E_F(y)\) for the measured quadratic defect interpolant at the same nodes:
\[
 E_F(y)=\tfrac12+y-\tfrac12y^2+\chi y(y-u),\qquad
 \chi=\begin{cases}
       (3u-2)/D(u)&\text{arithmetic},\\
       0&\text{star}.
      \end{cases}
\]
Indeed the forward actual second gap is \(u=p\); the correction in the arithmetic case vanishes at \(0,p\) and gives the exact \(N(u)/(2D(u))\) at \(2u\). In star, \(q=2-u\) has the same quadratic residual as \(u\). Thus the true \(T=\lambda A_2\) satisfies
\[
 T(y)=\lambda D_F(y)-\beta E_F(y),\qquad \beta=B\lambda .
\]
At \(H\) the exact terminal read gives
\[
 \beta\Theta=J,\qquad
 \Theta=\lambda/2-E_F(H),\qquad J=2L_4(0)-\lambda D_F(H).
\]
The two-front-D coefficient is \(pq(q-p)\Theta/H\) by direct quadratic interpolation. The true \(\Delta\ne0\) thus gives \(\Theta\ne0\); also \(J\ne0\) since the actual \(B\ne0\) and \(\lambda\ne0\).

Each reverse paid read \(x=r,t\) with normalized defect \(\rho_x\) gives the exact cleared row
\[
 Y_x=(\lambda D_F(x)-L_4(x)/\rho_x)\Theta+J(\lambda\rho_x-E_F(x))=0 .
\]
Reverse star has equal \(\rho_x\), so one can replace \(Y_t\) by \((Y_r-Y_t)/(r-t)\), using the true clock difference and cancelling the terms that depend only on \(\rho_x\).

For reverse A2, \(t=2r-H\). Let \(M\) be the actual cubic from the two forward D anchors and \(M_H=M(H)\ne0\). Put \(Z_t=M(t)-8M(r)\). It has degree at most two in \(r\): the highest term of \(M(2r-H)\) is eight times that of \(M(r)\). The true graph root \(M(r)=0\) and true S row give precisely \(\rho_t=-Z_t/(2M_H)\). In the A2 case use this paid expression in \(Y_t\), auditing \(Z_t\ne0\) from the actual reverse S defect. The independent true S row is then \(D(H-r)Z_t+N(H-r)M_H=0\). This reduces the high-degree node dependence without replacing the paid A2 tap by a guessed residual.

## Complete projections and exact lifts

In each case project the two paid rows and the S graph row in \(r\) against \(M(r)\). Strip only actual guard factors that do not depend on \(r\). Write \(A,B,C\) for these three necessary polynomials in \((H,u)\), with \(A\) from the S graph. For star forward use the exact folding \(w=(u-1)^2\) from the [previous forward-star proof](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-star-end/README.md); its input comprises the two equal-value anchors, not a temporal swap.

* **Arithmetic forward, reverse star.** The graph projection has two factors of bidegree \((9,6)\), with multiplicities \(1,3\). Against each, project both \(B,C\) in \(u\) to genuine univariate \(H\) polynomials of degrees \(571,564\). The first factor yields exact \(H\)-field degree/multiplicity \((1,2),(4,6),(8,6)\); the second yields the two latter degrees and powers. Every exact joint \(u\)-gcd is linear, supported on true \(L_4(p)=0\) except the degree-one \(H\) field, which forces \(3u-2=0\).
* **Star forward, reverse A2.** The three folded bidegrees in \((H,w)\) are \((54,18),(67,19),(74,27)\); \(A\) is irreducible. Reconstruct the first **univariate** \(H\) resultant \(\operatorname{Res}_w(A,B)\) exactly, degree \(1527\); after true \(H\)-only guard stripping, degree \(1057\). Its irreducible factors have degrees/multiplicities \((290,1),(641,1),(2,3),(4,30)\). At \(p=100003\) the first two individually fail to divide the common gcd of the nominal reductions of \(\operatorname{Res}_w(A,C)\) and \(\operatorname{Res}_w(B,C)\). This is an exact characteristic-zero *non-divisibility* test: if the primitive integer irreducible factor divided each true integer projection, its reduction would divide both modulo \(p\). No inference is made from a candidate residue or a change in leading degree of an individual factor. The degree-two \(H\) field has unit exact joint \(w\)-gcd; the quartic has exact degree-five gcd entirely on the folded true \(L_4(p)\ne0\) guard. Thus the surviving fields are fully excluded over all extensions.

All outer projections use the nominal polynomial identities and retain leading-coefficient loss at a specialized candidate. There is no inference from a bivariate gcd.

## Replay and scope

Run `SYMPY_GROUND_TYPES=flint python check_paid_phases.py` with SymPy 1.14/python-flint 0.8. The exact star/A2 projection uses the [Hadamard-bounded CRT algorithm](../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md#deterministic-exact-reconstruction-not-a-modular-search); optionally supply the matching `--fast-library` and select one branch with `--phase AS` or `--phase SA2`. The [native Lean scalar gates](../../lean/RKCert/Research/SDIRKEightDirtySevenBothSingletonMixedDisjointPaidQuadratic.lean) prove the measured arithmetic tap and determinant coefficient identities; the tableau ingress and exact fibre census remain paper/arithmetic. Other law pairs and the overall numerical stage interval are not asserted improved here.
