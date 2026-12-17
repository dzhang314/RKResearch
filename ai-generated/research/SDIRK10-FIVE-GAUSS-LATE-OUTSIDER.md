# One non-Gauss clock in the first five: finite forward blocks

**Theorem.** Consider a real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with exactly five nonzero pooled abscissae. They are the five Gauss nodes. Suppose exactly one of the first five physical abscissae is outside the Gauss set. An outside clock in physical slot 1, 2 or 3 is impossible by the [early-slot proof](SDIRK10-FIVE-GAUSS-CLOCKS.md#width-fifteen-an-isolated-early-non-gauss-clock-is-impossible). In slots 4 and 5 there are only finitely many possible actual first-five forward \(A\) blocks. No later physical abscissa, stage or weight is determined, and no surviving block is claimed to extend to an order-ten tableau. **Separate corollary:** in every such actual window all five normalized quadratic stage defects are nonzero. If \(qG=0\), the five individual weights therefore vanish. No assertion of \(qG=0\), globally unique outside clock, unrestricted width-fifteen exclusion, or change to 15–17 is made.

The scalar proof depends on the five nonzero pooled labels, not how many individually weighted labels cancel. The forward gauge and paid width-fifteen rank saturation are exactly the [five-Gauss proof](SDIRK10-FIVE-GAUSS-CLOCKS.md#five-physical-gauss-clocks-cannot-occur-at-15-stages); the first three physical rows are its Gaussian progression in the late-outside slots. Write \(x=c/\gamma\), \(a=g_5\), and use its true quadratic three-read interpolant \(U\) and \(h=H_1(X)g,\ d=D_1(X)g\). A forbidden padded strict-row duplicate is a duplicate of every rooted profile and contracts to fourteen strict stages, contradicting the unconditional floor, irrespective of extra labels.

## Fifth clock outside: a quartic

The first four rows are one of the certified Gaussian frames (repetition of the fourth clock would duplicate a strict row). For the unknown normalized fifth clock \(w\) the legacy two defect polynomials in \(a\) have coefficient degrees in \(w\) at most \(4,2,0\) and \(3,2,0\), in ascending powers of \(a\). The true four-tap solve has constant term degree at most three and \(a\)-coefficient degree at most one. The binary quadratic formula
\[
 \operatorname{Res}_{a;(2,2)}(Ea^2+Fa+H,\ Ua^2+Va+W)
     =(EW-HU)^2-(EV-FU)(FW-HV)
\]
bounds the resultant in \(w\) by degree eight. Each of the four exact prefix clocks gives a literal simultaneous duplicate root in \(a\), so their monic product divides the resultant. The legacy nonzero cut at the unused Gaussian fifth value proves the quotient nonzero. Thus the outsider \(w\) has a nonzero degree-at-most-four necessary polynomial. Both leading coefficients of the quadratic pair are independent of \(w\), nonzero by the legacy tape, so every such \(w\) has only finitely many defect values and actual strict fifth rows.

If \(a=0\), put \(R=V^{-1}(x_i^3)_{i=1}^4,\ S=V^{-1}(x_i g_i)_{i=1}^4\) and \(b(w)=(w-1,w^2/2-w,w^3/3-w^2,0)\). The two remaining constraints are \(w^3-w^4/4+b(w)R=0,\ b(w)S=0\). The eight coprime norm cuts below use a full quartic first polynomial, with leading coefficient \(-1/4\), against the other of degree at most three. Hence \(g_5\ne0\) also in this slot. The first four were already certified nonzero.

## Fourth clock outside: shared exact model and small polynomials

Let \(v=x_4\) be outside and \(w=x_5\) be Gauss, in normalized units. Set
\[
 T_3(v)=\prod_{i=1}^3(v-x_i),\quad m(v)=(J-I)U(v),\quad
 B(v)=H_1(v)-1-U_1-U_2D_1(v),\quad m-BU=\eta T_3 .
\]
The last identity holds from the actual first-three reads and the degree-three bound. At either unused Gauss fourth value \(B\ne0\) and the legacy \(V\) determinant is nonzero, proving \(\eta\ne0\). Then \(T_3(v)\ne0\) and the true fourth read \(B(v)g_4=m(v)\) imply \(B(v)\ne0\), \(g_4=m/B\), and \(g_4-U(v)=\eta T_3/B\ne0\); \(V\) is invertible even at \(m(v)=0\).

The true fourth three-tap solve has numerator degrees at most four after multiplying by \(B\), since its targets are \(B(v-1),\ B(v^2/2-v)+m,\ B(v^3/3-v^2)+D_1(v)m\). For the word defects \(e=Lx^3-x^4/4,\ f=L(Xg)\), their fourth numerators \(E_n=B e_4,\ F_n=B f_4\) then have degrees at most five and four. Let \(P_e,P_f\) be the quadratics interpolating their first three reads divided by \(g_i\). Both \(E_n-mP_e\) and \(F_n-mP_f\) are divisible by the **exact monic** \(T_3\): at \(v=x_i\) the literal three-tap solve copies row \(i\), with \(B(x_i),g_i\ne0\); thus those specialized reads agree. Write \(e_2=(E_n-mP_e)/(\eta T_3),\ f_2=(F_n-mP_f)/(\eta T_3)\), both of degree at most two.

For the actual fifth strict row \(\ell\), the four true moment targets determine \(\Lambda=\ell g-\ell U(X)\) as an affine function of \(a\) independent of \(v\). Its tap into stage four is \(B\Lambda/(\eta T_3)\). The prefix vectors \(x^3\) and \(Xg\) have degree-two interpolants \(X^3-T_3(X)\) and \(XU(X)-U_2T_3(X)\) on the first three points. At \(v\) their respective discrepancies are \(T_3(v)\) and \(v(g_4-U(v))+U_2T_3(v)\); multiplying by the fourth tap cancels \(T_3\) identically. Consequently the actual two residuals
\[
 A=A_0+A_1a=e_5-aP_e(w),\qquad
 C=C_0+C_1a=f_5-aP_f(w)
\]
have coefficients affine in \(v\), including at \(m(v)=0\).

On \(m\ne0\), all four prefix defects are nonzero, and invertible \(V\) gives \(F_4=GE_2\). The fitted factors of \(e,f\) are \(P_e(w)+(Be_2/m)(a-U(w))\) and \(P_f(w)+(Bf_2/m)(a-U(w))\). Set \(U_w=U(w),\ D=A_0 C_1-A_1 C_0,\ L_i=f_2 A_i-e_2 C_i\). The two true scaled constraints are \(E=mA+Be_2 a(U_w-a)=0\) and \(F=mC+Bf_2 a(U_w-a)=0\). Substitution in the two-quadratic formula gives the exact padded identity
\[
 \operatorname{Res}_{a;(2,2)}(E,F)
       =m^2 B\,[mD L_1+B L_0(L_0+U_w L_1)] .
\]
On the guarded physical fibre the bracket is therefore necessary, of degree at most eight in \(v\), including specialized degree drops or a repeated fifth defect root. For either Gauss \(w\) outside the first three, its nonidentity is certified by specializing the formal fourth \(v\) at the **other** Gauss node outside those three, where the un-deflated legacy cut and all scales are nonzero.

If \(w=x_i\) from the first three, \(a=U_w\) is an exact forbidden duplicate by the four-tap solve. In particular \(A_0=-U_w A_1,\ C_0=-U_w C_1\) identically: at the duplicate the rank solve copies the actual row and its response. Deflate once. The two remaining padded linear rows are \(m A_1-Be_2 a,\ m C_1-Bf_2 a\); their determinant is \(mB L_1\). The necessary \(L_1\) has degree at most three and is nonzero by the exact deflated legacy cut at either unused Gauss fourth value. Thus both types have finitely many necessary fourth clocks, without evaluating any huge eliminant.

At a fixed fourth clock the 20 affine guards below certify that \(A_1,C_1\) never vanish together for a repeated \(w\), and \(A_0,C_0\) never vanish together for a new \(w\). They are ordinary two-by-two determinants of the coefficient rows in \((1,v)\). In the repeated case with a true common root, at least one deflated row is a genuine linear constraint; in the new case at least one polynomial in \(a\) is nonzero, of degree at most two. Moreover \(a=0\) is impossible: in the repeated case use \(A_0=-U_w A_1,\ C_0=-U_w C_1,\ U_w=g_i\ne0\), and in the new case use the constant-term guard directly. This completes finiteness of all the regular fifth rows and the nonzero fifth defect.

## No fourth-outside zero quadratic defect

If \(m(v)=0\), then \(g_4=0\). Since \(F_4=ME_2\) and its first-four restriction is \(M_4V\) in the given basis, the restriction is invertible. By contrast \(GE_2\) has zero fourth read, so its global dimension is at most three: if dimension four it would equal \(F_4\). The first three \(g\ne0\) at distinct clocks give rank exactly three on \(g,Xg,X^2g\). Thus the fourth product \(g^2\) belongs to their span, with its factor equal to the true interpolant \(U\) by the first three reads. At all stages \(g(g-U(X))=0\), in particular \(a=0\) or \(a=U_w\). At an initial-clock repeat the latter again copies the strict row and is forbidden.

The zero-model columns \(e-gP_e(X), f-gP_f(X)\) have their first three reads zero and hence lie in a common line of \(F_4\): the first-three restriction has rank three. Their fourth reads are \(e_4,f_4\); a necessary fifth comparison is \(e_4 C-f_4 A=0\), without dividing by either fourth read. At the actual fourth \(g_4=d_4=0\), the pure primitives through quadratic have no error there. Using the two degree-two interpolants on the first three and the actual fourth diagonal gives
\[
 e_4=(I-J)T_3(v),\qquad f_4=(J-I)(XU-U_2T_3)(v).
\]
Thus the comparison has degree at most five in \(v\). The full cubic \(m\) and this comparison are coprime at the split prime 211, for all 28 literal choices (four diagonals; three repeated fifth labels with \(a=0\), plus two unused labels with both possibilities). This excludes the zero-fourth-defect fibre, without inverting \(m\) or \(g_4\). The first four are now nonzero in this slot as well.

## Exact replay and interpretation

The [shared replay](sdirk10-five-gauss-width15.py), SHA 8f6e8026b40f631a48065260a07864a5154e30000be250831e504e1c32f99fd1. Assertion-enabled default stdout f35ed300a399ed2a102b7db2495373380b50d89dedb79569a56c0f93139e6c3b and --early-outsider stdout cefb8d779c8ded52c07e0be1060f853d9303803ba5395d30653e1d6ab78b4566 are byte-identical to their frozen predecessors. New --late-outsider-guards stdout 0e338f8da00f2f471aa7f9ae616a20775162dcba4a98ce7f463837169491107d, exit 0. It gives the 28 cubic norm products 123, 44, 177, 194; 20 affine determinant products 8, 7, 19, 130; and eight quartic norm residues 187, 28, 9, 129, 185, 200, 17, 63. Norm checks are determinants of multiplication modulo the cubic or quartic with nonzero leading coefficient, so a comparison degree drop causes no loss of roots. The exact split/simple 211 place and Gaussian distinctness are the same as the legacy proof. Only coefficients are reduced, never a hypothetical fourth clock or fifth defect.

The rank guard, nonzero retained polynomial, and finite strict tap solve are distinct steps. Where the early slots do not exclude the window, \(\gamma\) and the first three rows are fixed by one of four Gaussian diagonals; the two late slots then have finite \(v/w\), and each has finitely many \(a\)'s and literal forward taps. This proves the theorem only for the first five rows of \(A\). It leaves every later row, all weights without the stated \(qG=0\) implication, and the existence of any order-ten completion open.
