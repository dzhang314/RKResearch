# Affine-coprime genuine quintic, actual silent eighth: star/cubic fifth is finite

This is an exact finite reduction, **not a nonexistence claim**. Work over a characteristic-zero field in the strict ten-stage SDIRK8 reverse-live nine-site stage chart. Physical first is the sole nonzero quadratic-defect row and is ordinarily and reversely silent. The nine nonfirst actual clocks are distinct. Physical eighth alone among these is ordinarily silent and actually reverse-live. The reverse numerator \(T\) is affine and the genuine quintic numerator \(S\) is coprime to \(T\). Neither actual literal early clock is an \(\ell_4\) Gauss root, the true tail amplitude coefficient is nonzero, and the literal early phase is star with true \(h_5=H_4(c_5/\gamma)\). A noncubic fifth and arithmetic front are separate.

## Signed true ordinary quartic

Use the [actual silent-eighth cubic and amplitude law](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md) and the [no-early-Gauss normal-tail setup](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-tail-slope-closed/README.md). Thus
\[
 u^3-4u^2-u+2=0,\quad x=1-\gamma,\quad c=x-\gamma u,\quad c_8=2c-x,\quad
 k=1+2u-u^2,\quad 2h(c)=k h(x).
\]
The actual early clocks are \(a=\gamma A_0,b=\gamma B_0\), \(A_0=2+2t,B_0=2-2t,2t^2=1\), with true nonzero amplitudes \(h_a,h_b\). Label \(r\) so \(T=X-r\), and let \(L_a=\ell_4(a),L_b=\ell_4(b),\Delta=(b-a)L_aL_b\). The two literal early equations write \(\Delta S=S_0+B J\); the actual tail equation is \(C(r)B+E(r)=0\). With \(C(r)\ne0\), use the exact profile
\[
 F(X)=\frac{C S_0(X)-E J(X)}{\Delta}=C S(X),\qquad
 F(x)=(x-r)X_0,\quad F(c)=k(c-r)X_0/2.
\]
Here \(F\) is a polynomial in the model variables, verified by exact division, and \(X_0\ne0\) in any actual candidate (ordinary terminal nonzero amplitude). The notation agrees with \(\boldsymbol{h}_i=F(c_i)/[C(c_i-r)]\), with no evaluation at an actual pole.

By the [simple signed cofactor identity](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-early-gauss-closed/README.md#simple-cofactor-and-deflation-at-the-genuine-ordinary-gauss-clock), the true monic ordinary nodal polynomial is
\[
 D_8=\frac{F}{[X^5]F}R_3+\lambda P_6,\quad P_6=(X-r)^2\ell_4,
\]
with \(R_3\) monic and \(\lambda\ne0\). All four physical pegs \(a,b,c,x\) are genuinely ordinary: distinct and \(F\) nonzero there. If \(V\) is their Vandermonde, interpolate \(C X_0P_6/F\) at these four pegs by the degree-at-most-three polynomial \(R/V\), using the exact divided coefficients. The interpolation values are
\[
 X_0 (a-r)L_a/h_a,\quad X_0(b-r)L_b/h_b,\quad
 2C(c-r)\ell_4(c)/k,\quad C(x-r)\ell_4(x).
\]
Then \(V C X_0P_6-F R\) is the nonzero multiple \(V C X_0D_8/\lambda\). Consequently exact division by the four peg factors gives a true missing quartic \(K\) for physical \(4,5,6,7\), up to scaling. The replay also removes exact scalar factors \(\gamma^2(x-a)(x-b)(c-a)(c-b)\), all true source units. It does not require a unit Vandermonde or a full-degree missing quartic in reduction.

## The symmetric actual physical fourth/fifth

The [pure-four and literal cubic fifth identities](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-star-cubic-zero-slope/README.md) make the true pure-four star row quadratic \(D(Y)=d_2Y^2+d_1Y+d_0\) from the cubic amplitude \(H_4\). This formula uses only actual early star and \(h_4=H_4(s),h_5=H_4(y)\), not any shared-root or seventh-hole premise. For \(s=c_4/\gamma,y=c_5/\gamma\) they imply \(D(y)=D(s)\). Because \(s\ne y\) and the exact \(d_1,d_2\) gcd is one, \(d_2\ne0\) and \(s+y=-d_1/d_2\).

Let \(\sum_{j=0}^3 a_jY^j\) be the literal cubic from
\[
 \frac{F(\gamma Y)-C(\gamma Y-r)H_4(Y)}{(Y-A_0)(Y-B_0)}.
\]
Both actual \(s,y\) are roots. Its leading \(a_3=\gamma^5[X^5]F\ne0\) is a source unit, not an assumed residue unit. It follows immediately that the four remaining ordinary clocks are algebraic over the prospective pair \((\gamma,r)\), by this true cubic and by the true ordinary missing quartic, even if their reduced degrees drop.

Set \(H_1=d_2a_2-a_3d_1,\ P=d_2^2a_1-d_1H_1\), and let \(m_j=[Y^j]K(\gamma Y)\). The signed cubic Vieta equations give \(P=a_3d_2^2sy\) and \(N=a_0a_3d_2^3-PH_1=0\). The actual quadratic with roots \(s,y\) divides the true ordinary missing quartic, giving the two homogenized remainder conditions
\[
 \begin{aligned}
 Q&=d_2^2m_2-d_2d_1m_3+d_1^2m_4,\quad J_1=d_2m_3-2d_1m_4,\\
 U_1&=a_3(d_2^3m_1-d_1Q)-J_1P=0,\\
 U_0&=a_3^2d_2^4m_0-a_3QP+m_4P^2=0.
 \end{aligned}
\]
The [native Lean scalar lemmas](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticStarCubicPair.lean) verify these cleared identities and alternative pivots over any commutative ring. The first-three physical chronology and identification of true nodal polynomials remain source-level. The exact replay removes from \(N,U_1,U_0\) only \(\gamma^3,\gamma^4,\gamma^6d_2\), respectively.

## Exact projection and complete local rank

The resulting cut degrees in \((r,\gamma)\) are \((4,37),(6,50),(8,62)\), and coefficient \(r^j\) has \(\gamma\)-degree at most the stated \(\gamma\)-degree minus \(j\). For two such cuts with degrees \((m,A),(n,B)\), substituting \(r=\gamma z\) in the padded resultant gives \(\gamma\)-degree at most \(nA+mB-mn\) for the original \(r\)-resultant. All three caps \(398,512,724\) are attained at \(p=1031,t=279,u=316\). This is a place of the genuinely degree-six coefficient field: the irreducible degree-two and degree-three defining equations are disjoint, and the indicated finite-field roots are simple. The exact degree-398 polynomial is also constructed independently from its ten-row integer Sylvester determinant modulo the exact cubic field relation and checked against the reduced resultant.

The full degree-398 parent therefore gives an integral algebraic actual \(\gamma\) at the chosen place. Its residue satisfies all three \(\gamma\)-projections. Their joint reduced gcd has degree \(253\) and all \(24\) factors, with multiplicities, are retained. In every factor field at least one original \(r\)-cut has unit leading coefficient at its full degree: \((4,6,8)\) throughout, except \((3,6,8)\) at \(\gamma=0\) in the residue. Thus actual \(r\) is also algebraic and integral, independently of any reduction of physical tableau coefficients. This proves the existence of a finite algebraic atlas for **all actual clocks**, with the silent clock fixed by \(2c-x\).

Among all \(29\) complete reduced pole factors, every one meets at least one source-unit loss in reduction. The printed ledger keeps those losses instead of discarding them. They include actual source no-pole values, actual quartic or quintic leading coefficients, true early clock differences, and actual nonzero tail coefficients. **None is assumed nonzero after reduction.** Lifting and eliminating those exceptional residue strata remains necessary for an exclusion. The unrestricted stage interval stays **10–11**.

Run the standalone Python replay `python3 check_pair_finite.py` with `python-flint==0.9.0`; no adjacent data file is needed. Native receipts are from Lean and matching Mathlib `4.36.0` only.
