# Implicit RK stage residuals, stiffness, and exact output reconstruction

Status: independently audited written theorem and exact low-stage minimax certificates. The accompanying exact arithmetic replay is not a Lean-native proof. This concerns an explicitly specified **stage-value residual** and equivalent output representations of implicit RK methods. It is not a universal model of roundoff or of a nonlinear solver's stopping rule. The ordinary RK tableau and its exact solution map are unchanged.

## 1. Two exact-equivalent outputs need not propagate a stage residual alike

For an implicit RK step, write the residual of an approximate stage vector \(\widehat Y\) as
\[
 r_i\coloneqq \widehat Y_i-y-h\sum_j a_{ij}
                  f(t+h c_j,\widehat Y_j).
\tag{1}
\]
Choose a row \(\boldsymbol\ell^\top\) such that \(\boldsymbol\ell^\top\!A=\mathbf b^\top\), if there is one. In particular, for invertible A,
\[
                   \boldsymbol\ell^\top\coloneqq\mathbf b^\top\! A^{-1}.
\tag{2}
\]
Then the usual weighted-slope output and the stage-value output are related by the exact identity
\[
\begin{split}
 y_b&=y+h\sum_i b_i f(t+h c_i,\widehat Y_i),\\
 y_\ell&=(1-\boldsymbol\ell^\top\mathbf1)y
                              +\sum_i\ell_i\widehat Y_i,\\
 y_\ell-y_b&=\sum_i\ell_i r_i .
\end{split}\tag{3}
\]
This follows by multiplying (1) by \(\boldsymbol\ell^\top\). It is valid for nonlinear f, independent clocks, and approximate stages, not just on the scalar test equation. At zero residual the two outputs give exactly the same method. Stiff accuracy is the special case \(\boldsymbol\ell=\mathbf e_s\), so the second output is the last stage itself. For singular A, any row satisfying the displayed row-space identity still works, but it need not be unique.

On the scalar linear test \(y'=\lambda y,\ z=h\lambda\), assume \(I-zA\) is invertible. The difference between the approximate and exact stage values is \((I-zA)^{-1}\mathbf r\). More generally add any constant row correction \(\boldsymbol\mu^\top\mathbf r\) to \(y_b\); it also leaves the exact method unchanged. The mathematical output error caused by the stage residual is then
\[
 (Q(z)+\boldsymbol\mu^\top)\mathbf r,\qquad
 \begin{split}
 Q(z)&\coloneqq z\mathbf b^\top(I-zA)^{-1},\\
 P(z)&\coloneqq\boldsymbol\ell^\top(I-zA)^{-1}
                                    =Q(z)+\boldsymbol\ell^\top .
 \end{split}\tag{4}
\]
The second identity uses \(zA(I-zA)^{-1}=(I-zA)^{-1}-I\). It holds whenever \(\boldsymbol\ell^\top A=\mathbf b^\top\).

For invertible A, \(Q(0)=0\) and \(Q(z)\to-\boldsymbol\ell^\top\) at infinity, while \(P(0)=\boldsymbol\ell^\top\) and \(P(z)\to0\). Thus the weighted-slope representation has no stage-residual response in the small-step limit; the stage-value representation removes its nonzero stiff-limit response. No single constant correction can have both properties for a nontrivial consistent method. This is an exact tradeoff even before arithmetic in the output expression or the stage solver is considered.

For differentiable nonlinear f and two stage vectors on a common domain, one may also use the exact componentwise averaged Jacobians along the connecting line segments. Their block diagonal matrix \(J\) gives \((I-h(A\otimes I)J)(\widehat Y-Y)=r\) and the corresponding weighted-output difference \(h(\mathbf b^\top\otimes I)J(\widehat Y-Y)\). Thus even the exact residual conversion can depend on the problem if the stage Jacobians differ; (3) itself requires no such Jacobian. We will keep the following minimax results on the scalar linear test (or its stated self-adjoint extension).

## 2. A sharp negative-real minimax theorem

Assume \(A\) is invertible, \(b_i>0\), and \(B A+A^\top B\succeq0\), where \(B=\operatorname{diag}(\mathbf b)\). Algebraic stability with strictly positive weights implies this inequality, since its matrix is \(BA+A^\top B-\mathbf b\mathbf b^\top\succeq0\). The residual norm in this theorem is the quadrature-weighted Euclidean norm and its dual row norm:
\[
 \|\mathbf r\|_B\coloneqq(\mathbf r^*B\mathbf r)^{1/2},
 \qquad
 \|v^\top\|_{B^{-1}}\coloneqq(v^\top B^{-1}\overline v)^{1/2}.
\tag{5}
\]
The residual magnitude is averaged over the stages using their positive output weights. This is one specified, mathematically natural normalization, not the only possible numerical-error metric.

**Theorem.** Among all constant rows \(\boldsymbol\mu^\top\), the exact minimax of the scalar output's stage-residual amplification on the negative real axis is
\[
 \min_\mu\sup_{x\ge0}\|Q(-x)+\boldsymbol\mu^\top\|_{B^{-1}}
               =\frac12\|\boldsymbol\ell^\top\|_{B^{-1}} .
 \tag{6}
\]
The unique minimizer is the midpoint correction \(\boldsymbol\mu=\boldsymbol\ell/2\), i.e. the average of the two mathematical outputs in (3).

For any correction, the limits at zero and infinity require the supremum to be at least the larger of \(\|\boldsymbol\mu^\top\|_{B^{-1}}\) and \(\|\boldsymbol\mu^\top-\boldsymbol\ell^\top\|_{B^{-1}}\), which is at least half their separation. Equality in that elementary Hilbert-space bound forces the midpoint. To see that the midpoint attains it for *every* x, note that \(I+xA\) is invertible: if it killed a nonzero vector, taking the B-inner product with that vector would contradict the accretivity of A. For every vector v,
\[
 \|(I+xA)v\|_B^2-\|(I-xA)v\|_B^2
                  =2x\,v^*(BA+A^\top B)v\ge0.
\]
Hence the Cayley transform \(S=(I-xA)(I+xA)^{-1}\) is a contraction in the B norm, and \(2(I+xA)^{-1}-I=S\). Formula (4) yields
\[
  \|Q(-x)+\tfrac12\boldsymbol\ell^\top\|_{B^{-1}}
      =\tfrac12\|\boldsymbol\ell^\top S\|_{B^{-1}}
      \le\tfrac12\|\boldsymbol\ell^\top\|_{B^{-1}} .
\]
This proves (6). The same bound holds on real self-adjoint nonpositive linear generators, with the state Hilbert norm and its stage B-weighted product norm, by orthogonal spectral decomposition into the negative-real scalar modes.

There is a limited problem-conditioned nonlinear extension. If the averaged Jacobians in Section 1 are all symmetric negative definite, put \(D=-J\). The block matrix \((A\otimes I)D\) is accretive in the positive inner product with matrix \((B\otimes I)D\), because its Hermitian part is \(D((BA+A^\top B)\otimes I)D/2\). The same Cayley calculation bounds the midpoint residual response in that derivative-dependent residual norm, with the corresponding dual norm of the output row. This does not make (6) a uniform theorem in a fixed nonlinear residual norm: the norm now depends on the actual stage Jacobians, and nonsymmetric dissipative systems are not covered.

## 3. Ordinary order forces a large stiff-limit functional

The output reconstruction row also has a lower bound coming directly from the ordinary rooted-tree conditions. It does not require algebraic stability, only positive weights, invertible A, and exact ordinary order at least p.

Put \(q=\lfloor(p-1)/2\rfloor\), and write
\[
                e_j\coloneqq j! A^j\mathbf1,\qquad 0\le j\le q.
\tag{7}
\]
The rooted sum of the two chain weight vectors, of total tree order \(i+j+1\), gives the exact pairings
\[
 e_i^\top B e_j=\frac1{i+j+1},\qquad
 \boldsymbol\ell^\top e_j=1\quad(1\le j\le q).
 \tag{8}
\]
The first identity follows since the tree factorial is \((i+j+1)i!j!\), including a missing branch when i or j is zero. The second follows from \(\boldsymbol\ell^\top A=\mathbf b^\top\) and the paid chain of order j. Finally
\[
 R_\infty\coloneqq\lim_{z\to\infty}R(z)
                     =1-\boldsymbol\ell^\top\mathbf1
\tag{9}
\]
on the usual scalar stability function \(R(z)=1+z\mathbf b^\top(I-zA)^{-1}\mathbf1\).

Equations (8) identify the span of the \(e_j\) isometrically with the polynomials of degree at most q in \(L^2[0,1]\): send \(X^j\) to \(e_j\). In particular they are independent by the positive Hilbert Gram matrix. On this space the output functional is \(P\mapsto P(1)-R_\infty P(0)\). Its squared dual norm is the exact endpoint kernel value, hence the norm on the full stage space must satisfy
\[
 \boxed{\ \|\boldsymbol\ell^\top\|_{B^{-1}}^2
 \ \ge\ (q+1)^2(1+R_\infty^2)
                 -2R_\infty(-1)^q(q+1)\ }. \tag{10}
\]
For completeness, take the shifted Legendre polynomials \(L_j(X)=\frac1{j!}(\frac{d}{dX})^j[X^j(X-1)^j]\). Integration by parts gives orthogonality to lower degrees and norm squared \(1/(2j+1)\) (its leading coefficient is \(\binom{2j}{j}\), and its integral against \(X^j\) is \(j!^2/(2j+1)!\)). Their endpoint values are \(1,(-1)^j\). Thus the squared functional norm on degree at most q is \(\sum_{j=0}^q(2j+1)(1-R_\infty(-1)^j)^2\). Sum \(2j+1\) and its alternating sum to get (10). This derivation uses the exact tree Gram rather than a stage-order simplifying assumption.

If the method is L-stable, \(R_\infty=0\), so the stiff-limit weighted-slope amplification in this residual norm is at least \(q+1\). For algebraically stable methods the best constant correction on the negative real axis is consequently at least \((q+1)/2\). For any s-stage positive-weight method with \(s=q+1\), (8) spans the entire stage space and (10) is equality. In particular:
- s-stage Radau IIA (ordinary order \(2s-1\), L-stable) has \(\|\boldsymbol\ell^\top\|_{B^{-1}}=s\);
- s-stage Gauss collocation (order \(2s\), \(R_\infty=(-1)^s\)) has squared norm \(2s(s+1)\).

These two statements also follow directly from collocation without formulas for individual abscissae. If \(\pi(X)\) is the root polynomial of the distinct nonzero collocation nodes, identify stage vectors with evaluations of degree-\((s-1)\) polynomials. For a slope polynomial, its integrated stage-value polynomial \(F(X)\) has \(F(0)=0\) and degree at most s. Write \(F=P+a\pi\), \(\deg P<s\). Then the integration output equals \(F(1)=P(1)-\pi(1)P(0)/\pi(0)\). This is precisely the output reconstruction row and gives \(R_\infty=\pi(1)/\pi(0)\). The shifted Legendre root polynomial for Gauss gives \((-1)^s\), and the right Radau root polynomial vanishes at one.

### An even-order tradeoff with one principal tree defect

Suppose \(p=2q+2\) is even. Include the next vector \(e_{q+1}=(q+1)!A^{q+1}\mathbf1\). Its cross-pairings with all the vectors in (8) are still paid. Its squared norm uses just one unpaid tree \(t_*\), whose root has two chains of size \(q+1\) as children. Define the relative principal residual
\[
        r_*\coloneqq(2q+3)((q+1)!)^2\,
                   \mathbf b^\top (A^{q+1}\mathbf1)^{\odot2}-1 .
 \tag{11}
\]
Let \(\Pi\) be the orthogonal projection of \(X^{q+1}\) onto polynomials of degree at most q in \(L^2[0,1]\), and subtract its corresponding stage vector from \(e_{q+1}\). The resulting \(w\) is orthogonal to all of (8). If \(C_q=\binom{2q+2}{q+1}\), the residual polynomial is \(L_{q+1}/C_q\). Its endpoint values and norm, together with (11), give
\[
 \boldsymbol\ell^\top w
      =\frac{1-R_\infty(-1)^{q+1}}{C_q},\qquad
 \|w\|_B^2=\frac{C_q^{-2}+r_*}{2q+3}.
 \tag{12}
\]
If the first displayed numerator is nonzero, then \(w\ne0\), so \(1+C_q^2r_*>0\). Orthogonal extension of the dual projection now gives the stronger bound
\[
 \boxed{\ \|\boldsymbol\ell^\top\|_{B^{-1}}^2
 \ge (q+1)^2(1+R_\infty^2)-2R_\infty(-1)^q(q+1)
   + \frac{(2q+3)(1-R_\infty(-1)^{q+1})^2}
                          {1+C_q^2 r_*}\ } .
 \tag{13}
\]
When the numerator is zero the earlier bound remains valid, including the degenerate zero-norm case of w. For L-stable methods the numerator is one, so the earlier bound is strict in every even order. In particular \(|C_q^2r_*|\ll1\) enforces a squared norm close to at least \((q+2)^2\); approaching the old lower \((q+1)^2\) requires the specific principal relative residual to grow positively. This is a relationship between one ordinary truncation coefficient and one specified stiff stage-residual sensitivity, not between their total realized ODE errors.

At p=2 a simple sharp example is the L-stable, algebraically stable two-stage Lobatto IIIC tableau \(A=\left(\begin{smallmatrix}1/2&-1/2\\1/2&1/2\end{smallmatrix}\right)\), \(b=(1/2,1/2)\). It has \(c=(0,1)\), \(\ell^\top=(0,1)\), \(r_*=1/2\), and \(\|\ell^\top\|_{B^{-1}}^2=2\), equality in (13). No growth statement in an unweighted component-maximum norm follows; for example stiffly accurate methods have \(\|\ell^\top\|_1=1\) regardless of order.

## 4. Full complex-half-plane minimax is different

Assume A is invertible, the weights are strictly positive, and the stage resolvent \((I-zA)^{-1}\) has no poles on the closed left half-plane, minimizing the amplification in (4) amounts to the smallest enclosing ball of the compactified row curve \(P(z)\), with center \(c_*^\top=\ell^\top-\mu^\top\) in the dual Euclidean norm. Conjugate symmetry permits a real center. For any specified center, the supremum over the left half-plane equals that over its imaginary boundary and the limit at infinity: apply the scalar maximum-modulus argument to each \(P(z)-c_*^\top\) paired with a unit-norm residual vector, on large left semicircles, then take the supremum over those residual vectors. This is not guaranteed if stage equations themselves have poles hidden by cancellations in the scalar stability function.

**Implicit Euler.** \(P(z)=1/(1-z)\) maps the imaginary axis to the circle with center and radius \(1/2\); the full-half-plane minimax correction is the same midpoint as (6).

**Two-stage Radau IIA.** The rational order-three tableau is
\[
 A=\begin{pmatrix}5/12&-1/12\\3/4&1/4\end{pmatrix},\qquad
       \mathbf b=(3/4,1/4)^\top,\qquad \ell^\top=(0,1).
\]
Put \(t=y^2\) for \(z=iy\). The denominator of \(P(z)\) is \(1-2z/3+z^2/6\) and
\[
 P(z)=\frac{(3z/4,\;1-5z/12)}{1-2z/3+z^2/6}.
\]
Using \(D(t)=1+t/9+t^2/36\), the squared distance to a real center \((a,d)\) is
\[
 \frac43a^2+4d^2+
 \frac{4-8d+t(13/9+4a/3-8d/9)}{D(t)}.
 \tag{14}
\]
For the negative-real optimal midpoint center \((0,1/2)\), this equals \(1+t/D(t)\), whose maximum is \(13/4\) at \(t=6\). Thus the maximum norm is \(\sqrt{13}/2\), not the negative-real optimum 1.

For \(c_*^\top=(-3/4,1/2)\), the fraction's numerator is identically zero and the squared radius on the entire imaginary boundary is \(7/4\). This is the true minimum, not merely an upper bound. Indeed this center is the convex combination
\[
 c_*^\top=\tfrac13 P(i\sqrt6)+\tfrac13 P(-i\sqrt6)
                       +\tfrac1{12} P(0)+\tfrac14 P(\infty).
\tag{15}
\]
The real part of \(P(i\sqrt6)\) is \((-9/8,5/8)\), \(P(0)=(0,1)\), and \(P(\infty)=0\). All four points in (15) have the stated radius. The weighted average of squared distances from any other center equals \(7/4\) plus its squared distance from \(c_*^\top\), so the maximum cannot be smaller, and the center is unique. The full-left-half-plane optimal constant correction is therefore \((3/4,1/2)\) and the optimal radius is \(\sqrt7/2\).

**Two-stage Gauss.** Its order-four tableau has weights \((1/2,1/2)\), matrix diagonal \(1/4\) and off-diagonals \(1/4\mp\sqrt3/6\), and \(\ell^\top=(-\sqrt3,\sqrt3)\). For row coordinates \(U=P_1+P_2,\ V=P_2-P_1\), the dual norm squared is \(|U|^2+|V|^2\). The exact rational functions are
\[
 U(z)=\frac z{1-z/2+z^2/12},\qquad
 V(z)=\frac{\sqrt3(2-z)}{1-z/2+z^2/12}.
\]
For \(z=iy\), let \(x=y^2/12\), \(D(x)=1+x+x^2\). The squared norm of the imaginary part is
\[
 H(x)=\frac{12x(4x^2-2x+1)}{D(x)^2}.
\tag{16}
\]
It has a unique maximum at the unique positive root \(x_*\) of
\(4x^4-8x^3-9x^2+5x-1=0\). Indeed the derivative is minus 12 times that quartic divided by \(D^3\); the quartic is negative on \([0,2]\) because \(4x^3(x-2)\le0\) and \(-9x^2+5x-1<0\), and strictly increasing beyond 2. Its value at \(8/3\) is negative, so \(x_*>8/3\). The conjugate pair at \(y=\pm\sqrt{12x_*}\) requires a radius of at least \(\sqrt{H(x_*)}\).

Take as center the midpoint of that conjugate pair, in (U,V) coordinates:
\[
 a_*=-\frac{6x_*}{D(x_*)},\qquad
 d_*=\frac{\sqrt3(2+4x_*)}{D(x_*)}.
\tag{17}
\]
The squared distance from this center to any imaginary-boundary row has form
\[
 a_*^2+d_*^2+\frac{A_0+B_0 x}{D(x)},
\]
where \(A_0=12-4\sqrt3 d_*\), \(B_0=12(4+a_*-(2\sqrt3/3)d_*)\), by direct expansion of U,V. At \(x_*\) this distance equals \(H(x_*)\) and has derivative zero (the difference of real parts vanishes there, and \(H'(x_*)=0\)). Moreover
\[
 K\coloneqq H(x_*)-a_*^2-d_*^2
      =\frac{12(4x_*^3-9x_*^2-3x_*-1)}{D(x_*)^2}>0.
\]
The cubic numerator divided by 12 is positive at \(8/3\) and increasing thereafter. Hence the quadratic \(K D(x)-(A_0+B_0 x)\) has positive leading coefficient K and a double zero at \(x_*\), so equals \(K(x-x_*)^2\). All boundary rows are within the candidate radius. It is thus globally minimax, and unique by the opposing conjugate pair's distance. Numerically \(x_*\approx2.678750835\), radius squared \(\approx6.642214590\) (radius \(\approx2.57725\)). The correction is \((U_\ell-a_*,V_\ell-d_*)=(-a_*,2\sqrt3-d_*)\) in these two coordinates, or approximately \((.0228,1.4579)\) in the original stage row. The negative-real optimum for Gauss2 instead has radius \(\|\ell^\top\|_{B^{-1}}/2=\sqrt3\).

These exact examples make the spectral-domain choice explicit; a minimax representation for the real negative axis is not generally minimax on the complex left half-plane. Neither is a general claim about an actual finite-precision stage solver, whose residuals need not be worst-case directions and whose output computation brings additional arithmetic.

## 5. Exact arithmetic replay

Run `python -B verify.py` with SymPy 1.14 or compatible. It independently enumerates and checks 19 paid ordinary conditions on six named low-stage methods (and verifies a failing next-order condition), the output identities with symbolic arbitrary slopes/residuals, the Legendre endpoint Gram for q=0 through 12, and the coefficient-basis quotient realization of Gauss and right Radau for s=1 through 12. It checks every algebraic complex-minimax identity and the positive-real-part pole guard. The final Gauss decimal line is display only; the exact polynomial certificate is checked before it. A separate proof reader independently checked Sections 1–4, including the nonlinear metric scope and the full complex-domain enclosing-ball certificates. The exact rational/real-closed algebraic calculations and the written general proofs have not been converted to a native Lean formalization.
