# Exact four-mass reduction and a real scalar fibre for the off-old dependent arm

In the [off-old dependent architecture](../erk12-f15-dependent-offold-nineteen-eleven), four genuine necessary scalar conditions for order twelve can be paid before fitting any forward head: the original third moment, the quiet no-tap \(w\) equation, the next paired condition, and the projected mixed quartic (the last only after the two actual safe quartics). On a guarded fixed late mesh the original elimination has only **one live affine mass-ratio equation**. The construction here gives a real example of these scalar conditions with all twelve distinct scalar labels. It is **not** a literal Runge–Kutta tableau: the lower pulls, actual higher tap bindings and other remaining original order constraints are not paid.

## 1. Original scalar moments and error cancellation

As in the preceding [late-rank certificate](../erk12-f15-dependent-offold-late-rank), use distinct \(a,b,w,z\), \(T=1-X\), \(A=1-a,B=1-b,S=1-w\), and \(P=K_5(X)(X-h)(X-e)\), monic degree seven, containing the literal zero. Write \(P_\star=(X-z)P,\ K_9=(X-w)P_\star\). On the actual scalar rule the only nonterminal labels with nonzero \(TP\) are \(a,b,w,z\), with genuine signed masses
\[
                 U_c=B_c(1-c)P(c)\quad(c=a,b,w,z).
\]
Here \(B_c\) is the integrated scalar weight, pooled at \(w\), not the individual raw \(w\) weight. Let \(p_j=I(T X^jP)\), and \(\bar p_j=\sum_c U_cc^j\). By degree-eleven exactness and the leading two coefficients of \(T X^jP\),
\[
 p_j=\bar p_j\ (j\le3),\quad p_4=\bar p_4+\epsilon_{12},\quad
 p_5=\bar p_5+\epsilon_{13}-(1-[X^6]P)\epsilon_{12}.
\]
For a scalar label \(c\) define the polynomials in its clock
\[
 F_j(c)=\frac{1+c+\cdots+c^j-(j+1)c^{j+1}}{(j+1)(j+2)},\quad
 J_i(c)=\frac{1}{1-c}\int_c^1(1-X)\prod_{q\in R_i}(X-q)\,dX,
 \quad R_3=\{a,b\},\ R_4=\{a,b,w\}.
\]
These are polynomial after the indicated factor of \(1-c\) is removed. They are the actual Fubini kernels for \(I(TX^jI_XF)\), not a discrete stage quadrature approximation.

The third condition sets
\[
 \epsilon_{12}=-\frac{18SB(A-B)}{13(3B-2A)}\,L,\quad
 L=L_aU_a+L_bU_b,\quad
 L_a=\frac{A(3B-2A)}{2BS}(a-w)(a-z),\quad
 L_b=\frac{B}{2S}(b-w)(b-z).
\]
Indeed \(L=\lambda_w\nu K^{a,b}\) by the actual dependent raw rows, and \(\gamma=(bL_aU_a+aL_bU_b)/L\). These formulas require the original \(A,B,S,3B-2A,L\) live. The no-tap and projected mixed scalar equations become, respectively,
\[
 \sum_c U_c(c-z)J_3(c)-13\epsilon_{12}/36=0,\qquad
 -\sum_c U_c(c+\gamma-w-z)J_4(c)
                      +\tfrac{13}{180}(-a+3b-5w+3)\epsilon_{12}=0.       \tag{1}
\]
For the first, \(P_\star=(X-z)P\) and the highest moment of its primitive receives \(-\epsilon_{12}/4\); the subtraction \(K_9/9\) adds \(-\epsilon_{12}/9\), since \(I(T(X-a)(X-b)K_9)=\epsilon_{12}\). For the second, write \(H=(X-z+\gamma-w)P\). Its \(TX^j\) moments differ from their four-mass model only at \(j=3,4\), by \(\epsilon_{12}\) and \(\epsilon_{13}+(\gamma-w-z-1+[X^6]P)\epsilon_{12}\). Substituting these in the original scalarized mixed condition cancels \(\epsilon_{13}\) and \([X^6]P\) **exactly**; the remaining correction is the second coefficient in (1). This is the same \(Q_{\mathrm{s}}\) as in the preceding certificate, still modulo \(Q_0,Q_1\).

## 2. The live fixed-late-mesh solve is affine in one ratio

Normalize \(U_b=1\) temporarily by homogeneity, and put \(r=U_a/U_b\), \(\sigma=-B^2/[A(3B-2A)]\), \(R=(a-z)r-\sigma(b-z)\). On substituting the third equation in the first equation of (1), the \(a,b\) factors are \(E_a=J_3(a)+A(A-B)(a-w)/4\) and \(E_b=J_3(b)+B^2(A-B)(b-w)/[4(3B-2A)]\), respectively. The exact identity \(E_b=-\sigma E_a\) yields
\[
                  U_w=-\frac{E_a R}{(w-z)J_3(w)}.
\]
Here \(w-z,J_3(w),E_a\) are required nonzero; nonzero \(U_w\) is a necessary physical recipient pivot, so \(R\ne0\). No individual nonzero raw weight is confused with nonzero pooled \(w\) weight. The zero-\(J_3(w)\) and other dropped-pivot branches are not excluded by the affine solve.

Use \(e(c)=(1,c,c^2)^{\mathsf T}\) and \(\ell=\sigma e(a)+e(b)\). The true moment vector of \(P_\star\) is
\[
            \mathbf m(P_\star)=(b-z)\ell+R\,Y,\qquad
              Y=e(a)-E_a e(w)/J_3(w).
\]
Also \(\mathbf m(I_XP)=\sum_c U_c(F_0(c),F_1(c),F_2(c))^{\mathsf T}\). The true paired determinant \(\det[\ell,\mathbf m(P_\star),\mathbf m(I_XP)]\) thus has a factor \(R\), now legitimately nonzero. After dividing, its coefficient of \(U_z\) is the fixed clock determinant with last column \((F_0(z),F_1(z),F_2(z))^{\mathsf T}\). When this determinant is nonzero it gives \(U_z\) affine in \(r\); its singular case is an uneliminated affine equation with zero slope.

The numerator of the second equation of (1), after multiplying by \(L\), has degree at most two in \(r\). At the forbidden \(r_{\rm dead}=\sigma(b-z)/(a-z)\), we have \(U_w=0\), \(\gamma=w\), and \(L=B(b-z)(b-a)/(2S)\ne0\). The extended affine solution for \(U_z\) does not contribute there, because \(z+\gamma-w-z=0\). The two remaining \(a,b\) terms cancel the displayed \(\epsilon_{12}\) correction by the exact degree-four kernel identity in symbolic.py. Thus \(R\) divides that numerator identically. The live ratio must satisfy its **affine quotient**. A nonzero quotient slope gives a unique rational live ratio at rational late clocks; a constant nonzero quotient excludes that mesh and the identically zero quotient remains separate. All original ratio and individual mass guards must still be checked.

## 3. Exact real scalar fibre

At \((a,b,w,z)=(1/5,1/2,4/5,9/10)\), the live solution is \(r=4793/38444\) and the dead ratio is \(25/14\). The two later signed masses relative to \(U_b\) are \(-1213283/101602\) and \(4092201/355607\), with effective mark \(\gamma=2979/19688\). Set \(U_b=10^{-7}\) and choose \(p_5= (60949/20000)10^{-7}\). The other true \(p_j\) follow from the exact formula above, including \(p_4=\bar p_4+\epsilon_{12}\). For monic \(P=X^7+\sum_{i=1}^6 q_iX^i\), these six moments determine \(q_i\) by the invertible rational positive Gram matrix of the weight \(T X\) on \([0,1]\). This positivity justifies the interpolation, not a claim that the physical scalar weights are positive.

Exact rational signs give six disjoint internal root intervals, all disjoint from \(a,b,w,z\), and the additional simple root 0. There are thus precisely seven real simple roots of \(P\), and one can assign two of the six nonzero ones to \(h,e\), leaving the other four for the old early \(s_0,u,x_0,y_0\). The actual scalar quadrature nodes are these seven roots and \(a,b,w,z,1\). It is exact through eleven by cardinal integration. The replay independently recomputes the actual four corresponding scalar cardinals by division of the full nodal polynomial; they give exactly the prescribed \(U_c\), nonzero including the pooled \(w\) mass. It also uses actual polynomial continuous integrals to verify the original third scalar payment, actual quiet \(G_\star\), next paired determinant, and projected \(Q_{\rm s}\). These are exact signs and rational equalities, not a near fit. The remaining lower/higher causal and two safe quartic requirements are not part of this witness.

## Replay

Python 3 and SymPy, no interval package or source checkout needed.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B witness.py | cmp - witness.log
