# The real coprime degree-drop F5 sheet: a quadratic gate and a low construction

This treats the coprime simultaneous degree-drop exception left separate by the actual grade-seven common-root filter. The necessary reduction is for actual order twelve. The construction at the end is **only an early scalar/forward core**; it does not earn the high canonical adjoints or an ordinary high stage bound.

Keep the classical exterior F5 geometry, with a physical signed mirror, a retained reflected-zero endpoint, eleven distinct nonendpoint honest nodes, nonzero scores, and the earlier assumptions for the actual grade-seven filter. In the coprime degree drop, the reduced honest cofactors of \(\nu,D_3\) on denominator \((T-1)P'_{11}(T)\) have degrees at most one and two. The span of \(\nu,T\nu,T^2\nu,D_3,TD_3\) is all \(P_3\) on this denominator: if the first cofactor has degree one, its three multiples leave one independent coprime direction; if its degree is zero, the degree-two condition on \(D_3\) and the last multiple give the same result. In the latter case degree at most one for \(D_3\) is already excluded by the affine-transport veto.

Since all five rows kill \(L,TL\) in \(S_7\), their reduced honest coordinates imply that \(L_i=p_*(T_i)\) on the eleven honest clocks, with \(p_*(1)=0,\ \deg p_*\le6\), by barycentric interpolation. To see the degree, the weighted read equations on \(L\) and \(TL\) mean \(\sum_i T_i^j L_i/((T_i-1)P'_{11}(T_i))=0\) for \(j=0,\dots,4\); the quotient \(L_i/(T_i-1)\) has interpolation degree at most five.

The signed square and the exact \(L\) moments on \(p_*\) give \(\lambda_w L_w(L_w-p_*(0))=0\). If \(L_w\ne0\), the polynomial relation extends to all scored scalar endpoints and the exact scalar moments give
\[
    \int_0^1(1-T)\bigl(p_*(T)/(1-T)\bigr)^2\,dT=0,
\]
using the exact \(L\) moments. This would make \(L_b=0\), impossible. Thus \(L_w=0\). Testing the relation with \(Tq(T)\) for \(q\in P_4\) gives the usual \(T(1-T)\) Jacobi polynomial, so \(p_*=A_*(1-T)k_5(T)\) with \(A_*\ne0\); the zeroth \(L\) moment fixes \(\lambda_w=1/42\). No assertion about the original origin score is needed here.

Put \(p=(1-T)k_5\). The exact \(L\) moments through six show that
\[
     f(T_i)\coloneqq\lambda_i p(T_i)P'_{11}(T_i)
\]
is the evaluation of a polynomial of degree at most three. The marked square gives more:
\[
  0=\frac{\langle L,TL\rangle}{A_*^2}
    =\sum_{i=1}^{11}\frac{T_i p(T_i)f(T_i)}{P'_{11}(T_i)}
    =-132[T^3]f .
\]
The last equality is simply the coefficient of \(T^{10}\) in the numerator; \(-132\) is the leading coefficient of \(p\). Thus \(f\) must be **quadratic or lower**, not an arbitrary cubic. The scalar degree-twelve and degree-thirteen moments must then agree with the seven-node Lobatto rule: compare the moments on the degree-twelve and degree-thirteen polynomials \(p^2,Tp^2\), respectively. Both rules give the same values from the marked square equations and \(\lambda_w=1/42\).

## An exact early core respecting the new gate

Choose \(f(T)=10^{-12}(T-1/3)(T-2/3)\), and prescribe the scalar rule by the degree-thirteen Lobatto moments as above. The literal second-clock ratio has a real root \(b\approx0.9496441197458737\) of
\[
  990b^7-1518b^6-803b^5+1996b^4-270b^3-455b^2+154b-84=0,
\]
giving true \(x=-b/(2(1+b))\). The actual third-clock ratio has a real root \(y\approx0.9311120319024707\). The forward and scalar construction uses the Jacobi interpolation perturbation of the trial clocks \(0.18,0.42,0.72\) and the five Jacobi nodes, with the same eleven real honest scores and physical endpoint mirror. The old origin score is nonzero but need not equal \(1/42\). The retained endpoint has zero \(L_w\) and live mirror tap \(-42a\). The replay `erk12-f5-Jacobi-degree-drop-quadratic-20261204.py` independently checks the real brackets, exact early ratio identity, moments, all guards, and all 37 original normalized weights through order six. No late \(D_3\) cofactor is asserted to have been paid merely from this early construction.
