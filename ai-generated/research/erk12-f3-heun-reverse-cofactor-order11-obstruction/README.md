# An original order-eleven obstruction for the one-pole reverse prefix

This is a necessary-condition obstruction for the exact Heun reverse-cofactor architecture of the adjacent order-ten packet. Retain its three-row old Heun head and literal five honest rows on the guarded sextic–cubic prefix, including the full free third tap \(q\). The subsequent honest clocks and score scale are not fixed. Assume the same single-pole trace prescription \(J_5(T)/(T-r)\), the score identity \(Cd+MJ_5=QH\) with \(C\) proportional to \((T-1)(T-r)\), and the lower adjoints and genuine cubic \(N/\nu\) and quadratic \(D_3/\nu\) of that construction. The honest clocks are distinct and avoid the Jacobi roots and the pole. Assume \(d(0)=0\), \(\deg d\le4\) and \(d\) coprime to \(J_5\). This result allows all guarded real embeddings of the chosen prefix fields. It does not rule out arbitrary 19-stage methods or other trace multipliers.

## The four new original marked conditions

Use the normalized original Butcher weight vectors and the exact rooted identity (7) of the order-ten packet. For a size-six tree \(t\), let \(\mathbf E_t\) be its actual primitive error on honest and retained stages. Order eleven requires its \(\lambda\)-moments through degree four to vanish. These come from the root with child \(t\) and up to four leaves; the rough pair cancels because its primitives of size six agree.

The following three further moments come from original rooted equations, not a choice of shape for the size-six errors. The lower rough cancellation gives \(\nu S_j=0\) on every input of size at most seven. In particular a unary extension of \(t\) gives \(\nu\mathbf E_t=0\). On size-eight inputs, (7) with \(k=2\) and the actual marked order conditions force
\[
 \bigl(a^2-2av/3\bigr)\nu S_8=0.
\]
The rough/mirror profiles agree in size eight because their children have size at most seven. The coefficient is nonzero at \(a=19/35,v=6/7\). Taking the size-eight root whose children are \(t\) and one leaf gives \(\nu T\mathbf E_t=0\). The decoder terms vanish under \(\nu\): they are scalar polynomials of sufficient degree and vanish at \(T=1\). On size-seven inputs, (7) with \(k=3\) gives \(D_3 S_7=0\); applied to the unary extension of \(t\) and using the genuine quadratic multiplier, this gives \(\nu T^2\mathbf E_t=0\). Finally apply \(\nu S_8=0\) to the double unary extension of \(t\); contracting the outer application of \(B\) with the actual \(N=n(T)\nu\) gives \(\nu n(T)\mathbf E_t=0\). Its genuine cubic term gives \(\nu T^3\mathbf E_t=0\). These computations use no order-twelve equation. In summary,
\[
       (\lambda T^j)\mathbf E_t=0\ (0\le j\le4),\qquad
       (\nu T^j)\mathbf E_t=0\ (0\le j\le3).                            \tag{1}
\]

## The late clocks eliminate themselves

Write \(H_5\) for the five already fixed honest clocks, \(s\) for the next honest clock, and \(H_\ell\) for the polynomial over the last seven honest sites. Thus \(H=H_5(T-s)H_\ell\). Define the degree-at-most-four residue
\[
 R_0(T)\coloneqq
   \left[\frac{(T-1)(T-r)}{Q(T)H_5(T)}\bmod J_5(T)\right],\qquad
 c_4\coloneqq [T^4]R_0.                                                \tag{2}
\]
Every denominator is guarded by the distinct non-Jacobi labels and \(Q\) coprime to \(J_5\). The finite residue calculation below also shows \(c_4\ne0\).

Set \(A(s)=-R_0(s)/J_5(s)\), and \(L_1(T)=A(s)(T-s)-c_4\). Since \(H_\ell/d\) is proportional to \(R_0/(T-s)\) modulo \(J_5\), one can choose \(P_3,Q_3\) of degree at most three with
\[
                       P_3d-Q_3J_5=L_1H_\ell .                        \tag{3}
\]
To check the degree of \(P_3\), the remainder of \(R_0/(T-s)\) has leading fourth coefficient \(-R_0(s)/J_5(s)\) by the divided-difference formula for \(J_5\); multiplication by \(T-s\) leaves \(R_0\). Thus \(L_1H_\ell/d\) modulo \(J_5\) has fourth coefficient zero. Then (3) defines \(Q_3\) by division, with degree at most three.

By (1), the row with entries \(\lambda_i T_i P_3(T_i)+\nu_i Q_3(T_i)\) annihilates every \(\mathbf E_t\). It is zero at the retained endpoint and at all seven late honest sites, by (3). On the six remaining honest sites (6) of the order-ten packet shows that this row is proportional to
\[
                 \frac{L_1(T_i)}
                 {\mathcal W(T_i)\,[H_5(T)(T-s)]'(T_i)} .
\]
The proportionality is a common nonzero factor. Thus the row condition is a barycentric coefficient identity on just these six sites, with no remaining adjustable late clocks.

For a literal size-six primitive, interpolate its first five values divided by \(\mathcal W\) by a quartic; let \(A_t(q)\) be its leading coefficient. Let \(P_t(s,q)/J_5(s)\) be the divided difference added when one also interpolates the next value at \(s\). The replay computes these from the original recurrence and the unique sixth forward row in the rank-six basis. The inherited tap is affine in both quantities, and the numerator \(P_t(s,q)\) has degree at most four in \(s\). Multiplication by \(L_1\) shows that the above barycentric pairing is \(L_1' A_t(q)+L_1(s)P_t(s,q)/J_5(s)\), up to that common nonzero factor. Substituting \(L_1'=-R_0(s)/J_5(s)\), \(L_1(s)=-c_4\) proves the exact necessary equations
\[
                       R_0(s)A_t(q)+c_4 P_t(s,q)=0                   \tag{4}
\]
for the original size-six primitives. They hold before any late chronology or score fitting.

## Exact coprimality of two original projections

The two-row minor of \((A_t,P_t)\) from literal size-six columns 0 and 7 (zero-based enumeration of the replay) is a nonzero cubic in \(s\), independent of \(q\). It must vanish by (4) and \(c_4\ne0\). Eliminate the affine \(q\) between the oriented equations (4) for columns 0 and 11. Reducing the resulting necessary polynomial modulo the cubic does not affect common roots.

The exact coefficients are in the sextic field extended by the irreducible fifth-clock cubic. Reduce at the compatible pair of residue roots \(y=70\), fifth clock \(=117\) over \(\mathbb F_{167}\). The replay verifies the two defining field equations, all rational denominators used, and the unit leading coefficient and modular inverse needed for the reductions. The two coefficient lists in descending powers of \(s\) are \([56,-59,71,36]\) and \([63,-38,69]\). Their resultant is \(71\) modulo \(167\), so the resultant in characteristic zero is nonzero. In particular this is not a search over possible real sixth clocks. It excludes every sixth clock and inherited tap in the stated chart, even before distinguishing the later physical order of the remaining clocks.

Run `python3 replay.py [path-to-order-ten-packet]` with SymPy and mpmath. The two upstream prefix files are hash-checked before use. The exact order-ten construction and its independently certified grade-eleven failure are unchanged. This scoped arithmetic proof does not alter an unconditional stage bound or claim Lean verification.
