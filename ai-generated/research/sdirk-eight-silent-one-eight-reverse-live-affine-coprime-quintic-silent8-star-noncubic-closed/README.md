# Exact noncubic star-fifth exclusion at the actual silent eighth

This closes the full noncubic star-fifth branch of the regular-tail no-early-Gauss affine-coprime genuine-quintic chart, over a characteristic-zero field and without ordering or positivity. The strict order-eight tableau would have ten stages, with its sole nonzero quadratic defect in the first physical row, silent both ordinarily and reversely. The nine remaining actual clocks are distinct. Their sole ordinarily silent row is physical eighth and is genuinely reverse-live. The reverse numerator \(T=X-r\) is affine and coprime to the genuine quintic \(S\). Neither literal early ordinary clock is an \(\ell_4\) Gauss root. The true tail coefficient \(C(r)\ne0\). The front is star, and the actual fifth amplitude is noncubic, so \(s=c_4/\gamma,\ y=c_5/\gamma=(3s-1)/2\) by the physical pure-four graph. This is an exclusion of the stated chart, not of the unrestricted ten-stage method.

## Five true scalar gates

The [signed true ordinary quartic construction](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-finite/README.md#signed-true-ordinary-quartic) sets \(a=c_2,b=c_3,c=c_9,x=c_{10}\), \(\Delta=(b-a)\ell_4(a)\ell_4(b)\), \(P_6=(X-r)^2\ell_4\) and reconstructs \(F=C S=(CS_0-EJ_0)/\Delta\). The genuine missing ordinary quartic is \(K\), from the signed interpolant \(R\) through \(a,b,c,x\). The actual silent eighth is not one of these ordinary pegs and does not enter their quartic. Its fixed gap is \(u^3-4u^2-u+2=0\), and the clock is \(c_8=2c-x\).

Use the [true paid noncubic fifth tap](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-noncubic-u0-closed/README.md#the-paid-rational-fifth-tap). Set \(E_2(Y)=(Y-A_0)(Y-B_0)\), \(D(s)\) the pure-four quadratic pivot, and \(U(h_5-H_4(y))=E_2(y)(y-s)V_5\) with \(U=\ell(y)+4D(s)(5-s)/3,\ V_5=d_1+d_2(s+y)\). The literal fourth and genuine rational fifth give the homogeneous equations \(H(s)=0,\ J(s)=0\) using the exact cubic
\[
 \widetilde H(Y)=\frac{F(\gamma Y)-C(\gamma Y-r)H_4(Y)}{E_2(Y)}
\]
and the cleared fifth equation \(U(\widetilde H(y)-\widetilde H(s))/(y-s)-C(\gamma y-r)V_5=0\). In particular the true noncubic fifth is not falsely forced to be a zero of \(\widetilde H\). Likewise the [two actual signed ordinals and independent terminal derivative](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-noncubic-d2-closed/README.md) give \(L(s)=0,\ G(s)=0\) using
\[
 \widetilde L(Y)=
 \frac{\mathcal V X_0(\gamma Y-r)\ell_4(\gamma Y)-H_4(Y)R(\gamma Y)}{E_2(Y)},
 \qquad
 U\frac{\widetilde L(y)-\widetilde L(s)}{y-s}-V_5 R(\gamma y)=0 .
\]
Here \(\mathcal V\) is the four-peg Vandermonde. The primitive gates \(H,J\) remove only a genuine \(\gamma\) factor and \(L,G\) remove only the verified \(\gamma^3(x-a)(x-b)(c-a)(c-b)\) factors. Both secants are polynomials, independent of reduced distinctness. These four gates do not divide by \(U\) or \(d_2\); their zero branches also have separate smaller certificates.

The equal true ordinary terminal and penultimate weights give the independent equation \(T_*(\gamma,r)=0\), where
\[
 T_*=k(c-a)(c-b)\frac{K(c)}{r-c}
       +2(x-a)(x-b)\frac{K(x)}{r-x},\qquad k=1+2u-u^2.
\]
Both displayed endpoint quotients are exact polynomial divisions; they remove only real nonpole factors at the candidate, not nonzero residues. This terminal read has pole degree three. The four other gates have pole degree two, \(\gamma\)-degrees \(13,17,17,21\), and \(s\)-degrees \(3,5,4,6\) respectively.

## Exact degree-673 diagonal with all leading behavior retained

Write \(\Gamma_{ij}=\operatorname{Res}_r(\operatorname{Res}_s(F_i,F_j),T_*)\), with \(F_i=H,J,L,G\) and nominal padded degrees. The five pairs \((H,J),(H,L),(H,G),(J,L),(L,G)\) use exact weighted caps \(764,673,891,927,1078\). Before the inner resultant, every coefficient of \(r^j\) has \(\gamma\)-degree at most the stated \(\gamma\)-degree minus \(j\), also for \(T_*\) with \(\gamma\)-degree 29. Thus \(r=\gamma z\) gives these valid outer caps by the usual homogeneous resultant factor. For example, \(\operatorname{Res}_s(H,L)\) has pole degree fourteen and weighted cap \(4\cdot13+3\cdot17=103\); the outer cap is \(3\cdot103+14(29-3)=673\). All caps are attained after reduction at \(p=1031,\ t=752,\ u=316\). These are simple roots in the compositum of the disjoint degree-two and degree-three coefficient fields. This gives a unit-leading exact \(\gamma\)-parent, so actual \(\gamma\) is algebraic and integral at the chosen place.

The main inner resultant is also constructed over the exact cubic field by a \(7\times7\) Sylvester determinant. For \(T_*=l r^3+a_2r^2+a_1r+a_0\), use the monic companion
\[
   z^3+a_2z^2+a_1 l z+a_0 l^2,\qquad z=lr .
\]
Horner reduction of \(l^{14}\operatorname{Res}_s(H,L)(z/l)\) in that monic cubic algebra is computed by three scalar coefficient recurrences. Its \(3\times3\) multiplication determinant is \(l^{28}\Gamma_{HL}\) up to the constant field scalings from denominator clearing. This identity first holds over the rational function field by the resultant product formula with multiplicities. Both sides are polynomials, so it holds at every \(\gamma\) after clearing the formal scale, **without** any assumption about \(l(\gamma)\) at a candidate. The [native companion lemmas](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticStarCompanionNorm.lean) verify the normalized cubic and multiplication step.

The replay verifies the complete exact quotient by multiplying back in the exact coefficient field. Up to nonzero constant normalization of the displayed factors it proves
\[
 \Gamma_{HL}
 =\gamma^{22}\bigl((x-a)(x-b)(c-a)(c-b)\bigr)^{14}
       T_{19}^{14}A_9^5 Q_{284}.
\]
The known factor product has degree 389. \(T_{19}\) is the [exact simultaneous tail-loss diagonal](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-tail-slope-closed/README.md#exact-tail-slope-and-finite-diagonal-with-total-loss-retained). \(A_9\) is a supplied small exact coefficient witness, certified by the product division and the exact bad-root identities below. The \(\gamma\) and four listed clock factors are genuine source units. The cofactor \(Q_{284}\) has full reduced degree 284 and joint gcd one with the other necessary projections. The leading-loss exponent **five** in the exact first parent includes two more than the common reduced projection exponent. Keeping the entire exact power makes the residual unit check valid, instead of inferring that the remaining reduced leading-loss roots are source-forbidden. The actual \(\gamma\) must therefore be an exact root of \(T_{19}\) or \(A_9\).

## Two exact terminal pole deflations, seven complete residual fields

In both branches the terminal polynomial retains its full degree three in every \(\gamma\) residue field. Let \(\rho\) be the present exact bad pole center, not the actual pole unless forced.

* \(T_{19}\): the true tail equations \(C(\rho)=E(\rho)=0\) follow exactly from the tail diagonal at \(\rho=-C(0)/[r]C\). The affine pivot is unit and \(\rho\notin\{a,b,c,x\}\), checked in all these fields. As a polynomial in \(r\) at this fixed exact \(\gamma\), \(F\), \(X_0\), and the interpolant \(R\) all have factor \(r-\rho\). Both products in the signed numerator \(\mathcal V C X_0 P_6-FR\) contain \((r-\rho)^2\). The exact known-clock divisions are independent of \(r\), and the endpoint divisions by \(r-c,r-x\) are coprime to \(r-\rho\). Thus \(T_*\) has exact factor \((r-\rho)^2\). Since the actual \(C(r)\ne0\), the original-field candidate instead solves the remaining linear pole equation.
* \(A_9\): put \(a_i=[s^i]H\), so the true \(a_3\ne0\) from the genuine quintic. Set \(B=d_2^2a_1-d_1(d_2a_2-d_1a_3)\) and \(L_0+L_1r=([r^2]a_3)B-([r^2]B)a_3\). The exact homogeneous evaluations at \(-L_0/L_1\) of the three **original** polynomials \(a_3,B,T_*\) are divisible by \(A_9\). \(L_1\) is a unit in all relevant fields. With \(\rho=-L_0/L_1\), the actual \(a_3(r)\ne0\) forbids \(\rho\) and \(T_*\) can be divided by \(r-\rho\) exactly. Its quadratic residual is kept whole.

At the chosen place the complete \(\gamma\) factor degrees of \(T_{19},A_9\) are \(2,7,10\) and \(1,2,6\) respectively. The first family yields three degree-one pole residuals. The second yields degree-two, both degree-one, and degree-two pole slots respectively. The exact quotients are integral (monic deflations with integral centers), and every reduction keeps its full degree. Across these seven fields the four original \(s\)-parents retain full degrees \(3,5,4,6\) and have joint gcd one. Thus the actual \(s\) would be integral but cannot solve them. No good reduction of the tableau or its weights was presumed.

Run `python3 check_noncubic_closed.py` using `python-flint==0.9.0`. It reconstructs and checks the exact norm, factor quotient and all complete fibers, without neighboring executables or supplied resultant tables. Native scalar code is checked with Lean and matching Mathlib `4.36.0`; the full tableau argument and finite arithmetic are source-level. Together with the [cubic fifth exclusion](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-closed/README.md), it closes all remaining star-front phases for the actual silent-eighth affine-coprime quintic. It does not close the regular arithmetic front or change the unrestricted strict SDIRK8 interval **10–11**.
