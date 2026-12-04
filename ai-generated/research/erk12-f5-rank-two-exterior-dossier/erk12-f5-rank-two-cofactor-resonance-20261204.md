# Shared cofactor roots do not rescue the rank-two exterior F5 sheet

This is the resonance extension of the first-three-honest-row rank-two dispatcher (`erk12-f5-rank-two-regular-dispatch-20261204.md`). Its physical assumptions, true rooted-tree moments, notation, and cofactor space \(R\mathbb R[T]_{\le3}/(KP')\) are identical. Do not add a regularity assumption: a root of \(R\) may coincide with an honest clock, one of the five interior Jacobi nodes, or the old scalar origin \(T=1\). The result is still about this exterior nineteen-stage architecture, not about arbitrary 19-stage ERK tableaux.

We already have
\[
 R(0)\ne0,\quad RV=-R(0)p/6\ \text{on honest rows},\quad
 TV=\alpha L,\quad V=U-\beta L,\quad V_w=U_w=L_w=0,\quad\lambda_w=1/42 .
\]
All \(V\) moments through seven and all \(V^2\) moments through three vanish. The genuine old scalar origin value of \(V\) is zero. The scalar quadrature and the seven-node Lobatto quadrature agree through degree eleven. None of these statements uses cofactor regularity. In particular \(R(0)=0\) cannot occur, and any honest root of \(R\) must be a root of \(p=(1-T)k_5\).

We show that the two original-transfer formulas used by the exact dispatcher also hold at resonances:
\[
                 (BL)_i=\omega(T_i-b)L_i,\qquad
                 X_{g,i}=Jg(T_i)-6Jg(0)U_i+(u+vT_i)L_i .
\]
As before \(g\in(1-T)\mathbb R[T]_{\le4}\), and \(X_g=B(Eg-6g(0)U-g(a)e_r)\). These formulas are needed at early rows only; their proof below earns them at every honest row.

## 1. Simple shared roots are matched scalar atoms

Let \(S=\gcd(R,p)\) be monic, \(s=\deg S\ge1\), \(D=R/S\). First suppose \(D\) has no root of \(p\); this includes two distinct shared roots, one shared root and a different nonshared root, and the degree-one cofactor. Necessarily \(D\) has degree at most one, \(D(0)\ne0\), and no root at any honest label. Set
\[
             V^*(T)=-R(0)(p/S)(T)/(6D(T)).
\]
Away from the roots of \(S\) and the reflected-zero terminal, actual \(V\) equals this model at scalar sites. At \(T=0\) models are compared only with a factor \(T\).

We first earn quadrature comparison for proper fractions over \(D\) and its square. Nothing is needed for constant \(D\). Otherwise \(s=1\) and \(D\) is a nonshared linear factor. The true moment of \(TSV\) equals the actual scalar sum of \(TSV^*\), whose numerator is a constant multiple of \(Tp\) and whose Lobatto sum is zero. Its polynomial part after division by \(D\) uses degrees at most six; its remainder is nonzero by coprimality. This earns agreement on \(1/D\). The true moment of \(TS^2V^2\) (mark degree three) similarly equals the scalar sum of \(TS^2(V^*)^2\), with numerator a constant multiple of \(Tp^2\) over \(D^2\). Its polynomial part uses degrees at most eleven; its Lobatto sum is zero; the coefficient of \(1/D^2\) is nonzero. The already earned \(1/D\) comparison gives agreement on \(1/D^2\).

For each shared node \(\sigma\), let \(\omega_\sigma\) be its positive Lobatto mass. Let \(\lambda_\sigma\) be its physical scalar mass, or zero if it is absent. Its actual value of \(V\) is denoted \(V_\sigma\) when present and can be assigned any value when the mass is zero. Use the true marked moments of \(V,V^2\) for \(j=1,\ldots,s\). The preceding comparison applies to \(T^j V^*\) and \(T^j(V^*)^2\). For constant \(D\) their degrees are at most six and \(12-s\), respectively. For linear \(D\), the polynomial portions have degrees at most five and nine, respectively. Thus these comparisons use the literal degree-eleven scalar exactness plus the just-earned fractions. Outside the shared nodes all the relevant modeled Lobatto evaluations vanish (the factor \(T^j\) handles the reflected-zero terminal). At a shared node the model is finite and \(V^*(\sigma)\ne0\). The Vandermonde in the distinct nonzero shared nodes gives, individually,
\[
 \lambda_\sigma V_\sigma=(\lambda_\sigma-\omega_\sigma)V^*(\sigma),
 \qquad
 \lambda_\sigma V_\sigma^2=(\lambda_\sigma-\omega_\sigma)V^*(\sigma)^2 .
\]
The first equation rules out \(\lambda_\sigma=0\). Combining the two gives \(V_\sigma=0\) or \(V_\sigma=V^*(\sigma)\); the latter is incompatible with the nonzero Lobatto mass. Therefore
\[
              \lambda_\sigma=\omega_\sigma,\qquad V_\sigma=0 .
\]
In particular each interior shared node must actually be an honest clock, and \(L_\sigma=U_\sigma=0\). The shared origin, if any, has the exact origin Lobatto mass.

When \(\deg R=1\) and \(S\ne1\), also earn **agreement with Lobatto in degree twelve**. Here \(V^*\) is a genuine degree-five polynomial. Apply the true \(T^2V^2\) moment. Its difference from the actual scalar sum of \(T^2(V^*)^2\) is exactly the now matched atom's modeled value; its Lobatto sum is the same modeled value at that atom. Thus the two scalar rules agree on \(T^2(V^*)^2\), a polynomial of degree exactly twelve. They already agree through degree eleven, hence they agree through degree twelve. This does not assert exactness for the integral at degree twelve.

## 2. A repeated shared root gives the same matching

The only case not yet covered is \(R=\gamma(T-\sigma)^2\) with a shared node \(\sigma\ne0\), so \(S=T-\sigma\), \(p_1=p/S\), and \(p_1(\sigma)\ne0\). Write \(V^*=a_0p_1/(T-\sigma)\), with \(a_0=-R(0)/(6\gamma)\ne0\), away from \(\sigma\).

The true moment of \(T(T-\sigma)V\) and the degree-six polynomial \(T(T-\sigma)V^*=a_0 T p_1\) imply exact mass matching at \(\sigma\). Indeed the model polynomial's only potentially nonzero Lobatto value is at \(\sigma\), and its value there is nonzero. The difference from the true \(T(T-\sigma)V\) sum is precisely the actual mass at \(\sigma\) times that value, or zero if no such atom exists. It follows that \(\sigma\) must be a physical atom with \(\lambda_\sigma=\omega_\sigma\). If it is the origin, \(V_\sigma=0\) already.

If it is honest, let \(H_2(T_i)=\lambda_i V_iP'(T_i)\) as in the regular proof; \(\deg H_2\le2\). Apply the literal \((T-\sigma)V^2\) moment. Off \(\sigma\) its terms are \(a_0 H_2(T_i)p_1(T_i)/P'(T_i)\); at \(\sigma\) its term is zero. The sum over **all** honest nodes of \(H_2p_1/P'\) is zero by degree at most seven, so the omitted term must be zero. Since \(p_1(\sigma)\ne0\), \(H_2(\sigma)=0\), hence \(V_\sigma=0\). Again \(L_\sigma=U_\sigma=0\).

Remove the equal \(\sigma\)-mass from both scalar rules. The remaining rules agree on polynomials through degree eleven. Their sums of \(TV^*\) also agree: the literal moment of \(TV\) is zero, the removed actual \(V_\sigma\) was zero, and the reduced Lobatto sum of \(TV^*\) is zero. Its simple pole remainder is nonzero, and its polynomial part uses degrees at most five. Thus the reduced rules agree on \(1/(T-\sigma)\).

## 3. Transfer at honest nodes with matched atoms

For an actual output \(X=BL\) or \(X=X_g\), let \(Z\) be the polynomial of degree at most six with \(RX/K=Z\) on the honest clocks. At every shared interior Jacobi node it vanishes there: that node is a physical honest row with \(R=0,K\ne0\). The model \(X^*=KZ/R\) can thus cancel one factor at each shared interior node. At a shared origin it cancels at least one factor from \(K(1)=0\).

The original five marked adjoints give \(\sum\lambda_i T_i^j X_i=\sum\omega_i T_i^j f(T_i)\) for \(j=1,\ldots,5\), where \(f=0\) for \(BL\) and \(f=Jg\) for \(X_g\). The \(Jg\) target has marked polynomial degree at most eleven, and both targets vanish at the origin. Set the old-origin \(X\) value to zero, as in the base moment equations.

For simple shared roots, the canceled \(X^*\) has denominator \(D\), and \(T^j X^*\) has polynomial part of degree at most \(8-\deg R+j\). This is at most eleven for \(\deg R=2\), and at most twelve for \(\deg R=1\) where the degree-twelve comparison was earned above. Proper fractions over \(D\) have already been compared. In these comparisons replace model values at each shared node by actual \(X_\sigma\); the same replacement works for both rules because the masses there are equal. For a repeated shared root, the model after one cancellation has at most a simple pole at \(\sigma\). Compare it on the two **reduced** scalar rules, with polynomial part degree at most \(6+j\), and restore the matched actual value at \(\sigma\). In either case the reflected-zero endpoint gives zero after each power \(T^j\).

The five marked equalities now compare values at exactly the five interior Jacobi nodes. At a matched node the value is the actual \(X_\sigma\); at other Jacobi nodes it is \(X^*(T)\). Their Vandermonde gives \(X_\sigma=f(\sigma)\) at every matched interior node, and \(X^*(T)=f(T)\) at all other Jacobi nodes.

For \(BL\), \(Z\) already vanishes at the matched nodes and now vanishes at all other Jacobi nodes, so \(Z=k_5\ell_1\). Off matched nodes this gives \(BL\) as an affine multiple of \(L\); at matched nodes both are zero. First-row strictness fixes the affine zero at \(b\). For \(X_g\), the polynomial \(TZ-RJg/(T-1)\) vanishes at matched interior nodes by the factors of \(Z,R\), and at the others by the comparison. Hence it is divisible by \(k_5\) just as in the regular proof. Its quotient at zero is \(-R(0)Jg(0)\), giving the same augmented transfer away from the matched nodes. At a matched node the transfer also holds because \(X_\sigma=Jg(\sigma)\) and \(U_\sigma=L_\sigma=0\).

Both actual inputs are therefore subject to the exact first-three dispatcher, whose cleared equations require only \(C_b,C_x\ne0\), not \(C_y\ne0\) and not regularity. The literal \(Q',K\) pair and the cofactor evaluations also remain valid. A matched node cannot be \(b\) or \(x\) by the forced nonzero \(L\) directions there, but it is legal to retain it at \(y\); the dispatcher multiplies the augmented equation by \(C_y\) without dividing at \(y\).

This closes the simple and repeated resonant cases left out of the original regular dispatcher. Together these exhaust \(\deg R\le2\) for this genuine rank-two exterior sheet. The earlier rank-one proof covers the dependent primitive case under the same physical hypotheses. No order-twelve bound for arbitrary width nineteen follows.
