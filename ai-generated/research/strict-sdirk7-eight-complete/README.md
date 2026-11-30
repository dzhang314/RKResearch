# No eight-stage strict SDIRK method has order seven in characteristic zero

There is no ordinary order-at-least-seven strict singly diagonally implicit Runge–Kutta method with at most eight stages over a characteristic-zero field. The common diagonal is required to be nonzero. In particular, together with the [exact nine-stage real witness](../strict-sdirk7-real-dirty/README.md), the **real minimum is nine**. The argument covers signed weights, all output masks, repeated clocks, negative diagonal, and all singular middle pivots. It is a mathematical lower proof with exact arithmetic replay, not a completed native Lean theorem about `HasOrder`.

## 1. The actual all-active remaining chart

Read in order the [visible ghost](../strict-sdirk7-eight-real-visible-ghost/README.md), [hidden head](../strict-sdirk7-eight-real-hidden-head/README.md), [four clock](../strict-sdirk7-eight-real-four-clocks/README.md), and [remaining ghost](../strict-sdirk7-eight-real-singular-ghosts/README.md) proofs. These exclude every zero output weight at width eight. The [two-live-tap](../strict-sdirk7-eight-real-one-zero-tap/README.md) result then forces two arithmetic A phases. The [actual third-seed](../strict-sdirk7-eight-real-clean-third/README.md) result gives six nonzero border seeds. The [equal-spacing](../strict-sdirk7-eight-real-equal-spacing/README.md) and [exceptional-spacing](../strict-sdirk7-eight-real-exceptional-spacing/README.md) results remove the equal case and spacings 1 and 2. These prerequisites are all characteristic-zero results. No use is made of an ordered-field sign count, the later real nonalignment proof, the nonzero middle pivot, the fourth clocks, or distinctness between the two banks.

Normalize the diagonal to one by \(B=zA\), \(z=1/\gamma\ne0\). Put \(x=B{\bf1}\), \(g=2Bx-x^2\), and \(g_8=\sigma\ne0\). The literal first three clocks are \(1,1+u,1+2u\); the last three in reverse order are \(z-1,z-1-v,z-1-2v\), where \(u,v\notin\{0,1,2\}\). The actual seed values on these rows are \(q_F(x_i)\) and \(\sigma q_R(x_i)\), respectively, using \(q_F(X)=H_u(X)/H_u(1)\), \(q_R(X)=H_v(z-X)/H_v(1)\), and the literal arithmetic profile
\[
 H_t(X)=t^2(t-1)-t(t-2)(2t-1)X+\tfrac12(t-2)(t-1)^2 X^2.
\]
The arithmetic guards \(\kappa(u)\kappa(v)d(u)d(v)\ne0\) hold, where \(\kappa(t)=1+2t-t^2\), \(d(t)=-2+t+4t^2-t^3=2H_t(1)\).

The four paid disjoint-support cuts force the true scalar equations \(Q=P=0\) after the two middle clock eliminations, without dividing by the middle moment \(T\). Use the [double Hermite deflation](../strict-sdirk7-eight-real-fourth-seam/README.md#a-causal-cut-cubic-in-both-spacings) only: at 0,1,2 the exact polynomial quotient jets of \(P\) by \(Q\) have lengths 3,2,1 in each spacing. The exact subtractions and divisions give
\[
 P=QH_v+V(v)(QH_u+V(u)P_*),\qquad V(t)=t^3(t-1)^2(t-2),
\]
with nonzero rational scalings understood for primitive integer representatives. Because \(V(u)V(v)\ne0\), the true candidate must satisfy \(Q=P_*=0\), each cubic in both spacings. These polynomial computations are regenerated independently in the replay. The other fourth-law results are not used in this exclusion.

## 2. The literal six-row Legendre rank consequence

In the nondegenerate signed weight form, the actual four-dimensional \(F_4=E_2^{\perp_b}\) contains the six columns \(g,xg,x^2g,L_3(x),L_4(x),g^2\). These are paid by order seven, as in the [center-free rank proof](../strict-sdirk7-eight-real-equal-spacing/README.md#1-actual-border-rank-and-a-simple-general-polynomial-condition). Restrict to the six literal border rows, divide each by its own nonzero seed, and interpolate the two three-row banks independently in the physical variable \(X\). This is legal even if sites collide **across** banks. Let \(A_F^j,A_R^j\) interpolate \(L_j/q_F,L_j/q_R\), respectively, for \(j=3,4\). Subtract the two identity blocks coming from \(1,X,X^2\); then necessarily
\[
 \mathcal M(\sigma)=[A_R^3-\sigma A_F^3,\ A_R^4-\sigma A_F^4,\ q_F-\sigma q_R]
\]
has rank at most one. In particular its nine two-by-two minors, each of degree at most two in \(\sigma\), must vanish.

Write \(D_j(u,v,z)\) for the determinant of \([H_u^2,H_uH_v(z-X),L_j]\) at the literal head three sites. If \(q_F,q_R\) are independent, project the first two columns of \(\mathcal M\) against their common annihilator, and eliminate \(\sigma\) between the two resulting affine scalar equations. If they are dependent, both determinants already vanish. Physical reflection uses \(L_j(z-X)=(-1)^jL_j(X)\) and swaps the two seed columns, giving the necessary symmetric equation
\[
 \mathfrak D=D_3(u,v,z)D_4(v,u,z)+D_4(u,v,z)D_3(v,u,z)=0.
\]
The code divides only \(u^3v^3\kappa(u)\kappa(v)d(u)d(v)\) from its primitive integer version. This quotient (also denoted \(\mathfrak D\)) and \(Q,P_*\) are symmetric. This argument retains aligned seed polynomials and does not assume any nonzero selected slope of the pencil.

## 3. A finite spectral algebra and four exact exceptional sums

Use \(S=u+v\), \(W=uv\). The symmetric reduction expresses \(u^i v^j+u^j v^i\) from \(W^{\min(i,j)}\) and the recurrence \(t_k=S t_{k-1}-W t_{k-2}\), \(t_0=2,t_1=S\). The exact resultants in \(W\), with nonzero contents suppressed, are
\[
 \operatorname{Res}_W(Q,P_*)=z^{16}F(S,z),\qquad
 \operatorname{Res}_W(Q,\mathfrak D)=H(S,z).
\]
They have bidegrees \((9,30)\), \((33,92)\) after the indicated division by \(z^{16}\). These fixed-size determinants remain necessary at any actual specialization, including a leading coefficient drop. Let \(R(S)=\operatorname{Res}_z(F,H)\) using the full nominal degrees. Every determinant term uses 92 entries of coefficients of \(F\) and 30 of \(H\); hence \(\deg R\le 92\cdot9+30\cdot33=1818\). The two full \(z\)-degrees persist modulo 101, where the resultant has degree 1818. Thus this is the exact degree and its leading coefficient is a unit at 101.

Four factors of the result are removed **over the rationals before reduction**:
\[
 G(S)=S^{40}(S-1)^6(S-3)^{10}(S-4)^5\mid R(S).
\]
Here are exact local reasons, without trusting the multiplicities suggested by the residue calculation. At \(S=a\) set \(S=a+t\) and work over \(\mathbb Q[t]/(t^e)\), with \(e=40,6,10,5\), respectively. For \(a=3,4\) replace both \(z\)-polynomials by their full-degree reciprocal polynomials; taking reciprocal in both changes the fixed-size resultant only by the sign \((-1)^{30\cdot92}\). The leading coefficient of the resulting \(F\) is now a unit at \(t=0\) in every case. Normalize \(F\) to be monic and factor its reduction as \(Z^r B_0(Z)\), with \(B_0(0)\ne0\), in the direct or reciprocal variable \(Z\). The replay performs exact truncated Hensel factorization \(F/\mathrm{lc}=A B\), \(A_0=Z^r\); the four degrees \(r\) are recorded by the replay. For the coefficient of \(t^j\), after known terms are subtracted, take \(A_j\) by multiplying the discrepancy by \(B_0^{-1}\bmod Z^r\), then divide the remaining discrepancy by \(Z^r\) to get \(B_j\). The replay checks all coefficients of the product and the monic degree bounds. In the free rank-\(r\) algebra on \(A\), multiplication by the actual \(H\) has determinant zero modulo \(t^e\), verified by exact rational truncated arithmetic. This determinant is the norm resultant \(\operatorname{Res}_Z(A,H)\). Multiplicativity of the resultant and the unit leading scale show \(R(a+t)=0\bmod t^e\), proving the four exact divisibilities. Since \(G\) is monic integral, \(R/G\) is integral, without a large coefficient reconstruction.

Do not discard the corresponding actual sums using only that divisibility: the exact \(z\)-gcds of the two full polynomials evaluated at \(S=0,1,3,4\) are \(z^4,z^2,1,1\), respectively. This is computed with the true smaller degrees where applicable; since \(z\ne0\), none of those sums is possible. All other candidates satisfy \(R/G=0\), of exact degree 1757. The complete modulo-101 factorization after the division retains that degree, with no member at one of the four removed sums.

## 4. Every geometric residue fiber and the lift

Work over \(O=\mathbb Z_{(101)}\). Normalize the unit leading coefficient of \(R/G\) and form the finite free algebra on \(S\). The leading coefficient of \(F(S,z)\) in \(z\) is a unit there (checked in every residue component), so it defines a second monic equation and a finite free algebra on \(S,z\). The leading \(W^3\) coefficients of \(Q,P_*\) depend only on \(z\); their reductions are coprime polynomials. Take a linear combination of the two cubic equations whose leading coefficient is a unit of this algebra, then normalize to a monic equation. Finally adjoin \(u\) by the monic equation \(u^2-Su+W=0\) and set \(v=S-u\). The resulting algebra is finite free over \(O\). In it the actual equations \(H,Q,P_*,\mathfrak D\) select joint points. The computation does not identify a joint point merely from matching roots of separate projections.

The program factors the full degree-1757 residue polynomial and verifies every factor by exact finite-field arithmetic. Its 17 degrees are
\[
 1,1,2,2,4,4,7,15,17,25,40,44,60,65,175,283,1012 .
\]
At each residue \(S\), the \(F,H\) gcd is exactly linear in \(z\). With that exact \(z\), the \(Q,P_*,\mathfrak D\) gcd in \(W\) is one in nine components, and linear in precisely eight (degrees \(1,2,7,17,44,60,65,175\)). At every joint root, examine both ordered pairs \((u,v)\), using a quadratic extension if needed. Both literal arithmetic spacings and all six interpolation denominators are nonzero. The nine quadratic minors of \(\mathcal M(\sigma)\) have coefficient matrix of rank three in every checked geometric field. Thus no column \((1,\sigma,\sigma^2)\) can be in its kernel, even over a larger field. The code verifies factor products, irreducibility, leading degrees, joint gcds, guard values, and both orientations.

For completeness the finite-free transfer works as follows. A list of elements in a finite free \(O\)-algebra generates the unit ideal if its reductions do so: the multiplication map into the algebra is surjective modulo 101, hence has a full-size minor unit in \(O\). Absence of a common *geometric* zero in the finite residue algebra implies precisely that unit ideal condition, even for nilpotents. First use this argument with the joint selection equations and each border interpolation denominator to make those denominators invertible modulo the joint ideal. Clear them in the three-row determinants of the nine-by-three minor coefficient matrix. The joint equations and the entire list of cleared determinants have no common geometric residue zero by the rank test. The same unit-ideal argument excludes any such characteristic-zero point, regardless of the valuations of hypothetical coefficients or of \(\sigma\). This is not an inference from an empty set of \(\mathbb F_{101}\)-rational tableaux. It uses neither a good reduction hypothesis for a tableau nor a completeness claim over extension fields based on prime-field enumeration alone.

The resulting contradiction proves the width-eight lower bound. A shorter strict method can be padded to width eight by adding physical rows with the same nonzero diagonal and zero new output weights; no old row depends on a new one, so every ordinary rooted condition is unchanged. Thus there is no shorter method. The independent real witness therefore gives minimum nine; the lower argument does not assert a rational nine-stage witness or a statement over arbitrary rings.

## Replay and Lean scope

Run `python3 -B check-complete.py` with Python 3, SymPy, python-flint 0.9, and the adjacent fourth-seam and visible-ghost sources. The script regenerates the exact projections, checks the small truncated rational norm certificates, and performs the full finite-free residue audit; it does not need large stored resultant tables or a modular CRT guess. The [portable coefficient-matrix lemma](../strict-sdirk7-eight-real-exceptional-spacing/QuadraticPencilScalar.lean) kernel-checks the singularity consequence of three vanishing quadratics. `ProjectionScalar.lean` checks the elementary symmetric cubic substitution used in the reducer in stock module style. The complete characteristic-zero order-to-finite-algebra argument is the mathematical proof above, not a native `HasOrder` theorem.
