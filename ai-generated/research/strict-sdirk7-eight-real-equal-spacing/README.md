# A center-free border rank test excludes equal spacing in the remaining SDIRK7 chart

For an eight-stage strict SDIRK tableau of ordinary order at least seven, with a nonzero common diagonal, the two arithmetic chronological spacings cannot be equal. This is a characteristic-zero obstruction in the already required all-active A/A chart. It covers every raw cross-bank clock collision and keeps \(T=0\). The new border rank test in Section 1 applies also to **unequal** spacings.

The [one-zero-tap](../strict-sdirk7-eight-real-one-zero-tap/README.md) and [clean-third](../strict-sdirk7-eight-real-clean-third/README.md) packets establish that any remaining candidate has all weights nonzero, both arithmetic phases, \(\kappa(u)\kappa(v)\ne0\), and all six literal border seed entries nonzero. Write \(B=A/\gamma,\ z=1/\gamma,\ x=B{\bf1},\ g=2Bx-x^2\), and \(\sigma=g_8\ne0\) in the usual normalization. Use one-based indices. The physical head clocks are \(1,1+u,1+2u\); the rear clocks in reverse order are \(z-1,z-1-v,z-1-2v\).

## 1. Actual border rank and a simple general polynomial condition

Set \(q_F(X)=H_{\rm A}(u;X)/H_{\rm A}(u;1)\) and \(q_R(X)=H_{\rm A}(v;z-X)/H_{\rm A}(v;1)\). The literal first three seed values are \(q_F(x_i)\), and the literal last three are \(\sigma q_R(x_i)\). Denote by \(L_3,L_4\) the shifted Legendre polynomials scaled to the interval, as in the [four-clock packet](../strict-sdirk7-eight-real-four-clocks/README.md).

The actual grade-four defect space \(F_4\) has dimension four, and contains the six columns
\[
 g,\ Cg,\ C^2g,\ L_3(x),\ L_4(x),\ g^2 .
\]
Here \(g^2\) is the coordinatewise product of two degree-two homogeneous defects and is again a homogeneous grade-four defect. Multiplication by clock pays the two successive clock advances. For clarity on the polynomial columns, \(F_4=E_2^{\perp_b}\): inclusion is paid by grade \(4+2=6\), and each side has dimension four by nonsingularity of the weight form and the actual stage ranks. \(E_2\) is spanned by \(1,x,x^2,g\). Each displayed Legendre polynomial is orthogonal to \(1,x,x^2\) by the uniform moments and to \(g\) by the paid first-defect moments. This membership does not require uniqueness of untruncated scalar profiles in \(E_4\).

Restrict these six columns to the literal six border rows and divide each row by its own nonzero seed. Interpolate each of the two three-row banks separately in the same physical polynomial variable \(X\). This is an invertible row operation within each bank, even if a clock has a peer in the opposite bank. For \(j=3,4\), let \(A_F^j\) and \(A_R^j\) be the quadratics interpolating \(L_j/q_F\) and \(L_j/q_R\), respectively, on their three physical sites. After interpolation the first three columns are the identity block in both banks; the last column is \(q_F\) in the head and \(\sigma q_R\) in the rear. Subtracting the first bank from the second and scaling the last three columns by their nonzero factors shows that the affine coefficient pencil
\[
 M(\sigma)=
 [\, A_R^3-\sigma A_F^3,\quad A_R^4-\sigma A_F^4,\quad q_F-\sigma q_R\,]
\]
has rank at most one. All columns here are expressed in any common quadratic basis. In particular the nine \(2\times2\) minors are quadratic polynomials in \(\sigma\). No weight inversion beyond the established all-active identity, middle clock, or \(T\) is used.

There is a smaller projection condition even without computing all nine minors. Let \(n\) be the cross product of the coefficient vectors \(q_F,q_R\). If these are independent, the third column of \(M(\sigma)\) is nonzero. Hence both first columns are multiples of it, and \(n\) annihilates them. Eliminating \(\sigma\) from the two resulting affine equations gives
\[
 (n\!\cdot\! A_R^3)(n\!\cdot\! A_F^4)
 -(n\!\cdot\! A_R^4)(n\!\cdot\! A_F^3)=0.
\]
If \(q_F,q_R\) are dependent, the same equation holds with \(n=0\), without claiming any ratio. Equivalently, let \(D_j(u,v,z)\) be the determinant of the three columns \([q_F^2,q_Fq_R,L_j]\) on the literal head \(1,1+u,1+2u\). By Vandermonde change of basis and multiplication of each row by \(q_F\), these represent the two head projections up to a common nonzero scalar. Reflection and interchange of \(u,v\) give the rear counterparts with signs \(-(-1)^j\), using \(L_j(z-X)=(-1)^jL_j(X)\) and interchanging the first two columns. Thus the following explicit scalar identity is necessary:
\[
 D_3(u,v,z)D_4(v,u,z)+D_4(u,v,z)D_3(v,u,z)=0 .
\]
Fixed nonzero \(H_{\rm A}(s;1)\) denominators can be cleared to turn this into a polynomial. It is only a necessary reduction in the unequal-spacing chart.

## 2. Equal spacing gives three simple parity alternatives

Suppose \(v=u\). In the centered basis \(t=X-z/2\), write a quadratic coefficient vector as its even pair \(e\) (degrees zero and two) and odd coefficient \(o\). Put \(A=A_F^3,\ D=A_F^4,\ q=q_F\). Reflection sends \(q_R=q_F(-t)\), \(A_R^3=-A_F^3(-t)\), and \(A_R^4=A_F^4(-t)\). Thus the pencil columns in even/odd coordinates are
\[
 \left(-(1+\sigma)A_e,(1-\sigma)A_o\right),\quad
 \left((1-\sigma)D_e,-(1+\sigma)D_o\right),\quad
 \left((1-\sigma)q_e,(1+\sigma)q_o\right).
\]
Rank at most one necessarily forces the following, with no sign assumption on \(\sigma\):

- \(\sigma\notin\{-1,1\}\): all three determinants among the even pairs \(A_e,D_e,q_e\) vanish.
- \(\sigma=1\): every product of an entry of \(A_e\) by \(D_o\) or \(q_o\) vanishes.
- \(\sigma=-1\): \(\det(D_e,q_e)=0\), and every product of \(A_o\) with an entry of \(D_e\) or \(q_e\) vanishes.

These are conditions on \(u,z\) only. Each residue computation below finds a nonzero member of **each** necessary-zero list.

## 3. Exact causal projection and finite-free lift

Use the actual pivot-free \(Q,P\) from the crossing proof, now with \(v=u\). After the usual globally divisible \(z\)-powers have been stripped, their \(z\) degrees are \(6,14\). Their complete fixed-size \(\mathrm{Res}_z\) has degree 192 and, up to a nonzero constant, factors as
\[
 u^{68}(u-1)^{48}(u-2)^{28} f_{48}(u).
\]
The code checks exact division by the displayed factors and verifies the degree-48 quotient, without an assumption that it is irreducible. The literal nonzero spacing omits \(u=0\). For \(u=1,2\), the true exact gcd in \(z\), after dropping only an allowed nonzero-\(z\) power, is respectively \(z^2-10z+20,\ z^2-6z+6\). Both roots of the first polynomial modulo 11 and of the second modulo 13 fail all three parity alternatives by the tests above.

On \(f_{48}\), retain the true degrees of its coefficients and reduce the \(z\) equations exactly modulo it. Modulo 13 the full \(u\) polynomial factors into component degrees \(2,2,7,10,10,17\) (all verified irreducible); on each the reduced first equation retains its \(z\) leading coefficient and the joint \(z\)-gcd is linear. At that actual common residue \(z\), the calculator checks nonzero \(z\), the seed normalization and literal border nonzero conditions required for interpolation, and a nonzero entry in each of the three parity obstruction lists. No projective matches were replaced by overlap of separate projections.

To lift, work over \(O=\mathbb Z_{(p)}\); make the chosen exact \(u\) and first \(z\) equations monic using their unit leading coefficients. This gives a finite free \(O\)-algebra on \(u,z\); its joint fibers satisfy the other \(z\) equation (for the two fixed spacings only the indicated monic quadratic is needed). Clearing the listed denominator factors, there is no finite geometric point of the algebra at which the other equation and any required guard fail, or at which the other equation and an entire parity obstruction list vanish. Equivalently each such list generates the unit ideal modulo \(p\), as can be checked in the displayed components. Its multiplication map is then surjective modulo \(p\), has a full-size minor unit at \(p\), and is surjective over the rational algebra. This proves guard nonvanishing and excludes all three exact parity alternatives in any characteristic-zero field. No actual method has been assumed to specialize to the selected prime.

Run `python3 -B check-equal-spacing.py` with Python 3 and SymPy. The scalar Lean file checks the abstract projection and the key parity-scaled minor. The written physical proof and exact specialization are not an assembled native HasOrder theorem.

Thus the remaining real equality problem is the all-active, dirty, **unequal A/A** chart, with exactly two negative weights and at least five distinct live clock values. The unrestricted interval remains \([8,9]\).

