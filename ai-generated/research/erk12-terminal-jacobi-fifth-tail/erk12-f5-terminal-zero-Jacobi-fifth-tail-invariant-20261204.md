# A six-column fifth-adjoint obstruction on the terminal-zero F5 Jacobi sheet

This is a fifth-adjoint order-twelve **necessary condition** for the existing terminal-zero exterior F5 chart. It qualifies the exact all-mixed quartic construction: **no choice of its three remaining weighted tableau controls can pay all the size-six fifth marks**. A control can pay the first short mark while the invariant is nonzero. This is not a no-go for a different mesh, for another F5 chart, or for general nineteen-stage explicit Runge–Kutta methods.

Let \(T=1-c\), \(K=T(T-1)\), \(k_5=(2T-1)(66T^4-132T^3+84T^2-18T+1)\), and \(p=(1-T)k_5\). Use the published rank-one honest chart, with eleven distinct honest nonendpoint nodes, a zero-output-weight old endpoint, the signed pair at rough clock \(a\ne 0,1\), and the retained reflected-zero stage of weight \(1/42\). Its rough-to-honest vector is \(L_i=A_*p(T_i)/(T_i-\zeta)\), where \(A_*\ne0\); at the rough and retained endpoint indices \(L=0\). The honest nodes avoid the roots of \(k_5\), \(\zeta\), and the endpoints, and \(k_5(\zeta)\ne0\). Let \(P_5,P_6\) be the monic polynomials on the chronological first five and last six honest nodes. The exact scalar interpolation relation is
\[
 \lambda_j p(T_j)(P_5P_6)'(T_j)=\varepsilon f(T_j),\qquad
 \varepsilon\ne0,\qquad f\in (T-\zeta)^2P_2 .
\]
Use actual canonical pure adjoints \(D_0=-\nu,\ D_1=-a\nu,\ D_2=-(2av/3)\nu\), \(D_3,D_4\), and \(N=\nu B\) with the specified common-root cofactor formulas. The tail moment systems defining the last six donor columns are assumed nonsingular. These conditions are all verified on the fixed quartic mesh; the result does not assume a fit of the three free weighted entries.

## Why the fifth adjoint must annihilate these actual sources

Write \(\mathbf F_t=(t!/|t|)\boldsymbol\Phi_t(A)\). The actual compensated source is the difference between its base values and the quadratic derivative decoder applied to its five head values. Let \(S_6\) be the span of these sources over trees of size at most six, \(E\) the base evaluation, \(Jg(T)=\int_T^1g(s)\,ds\), and \(e_r\) the rough coordinate vector. Set \(H=E(T^3K)\).
Four short trees already give all of \(E(KP_3)\). In the following literal short profiles, the polynomial listed is the compensated source divided by \(K\); all immediate subtrees have size at most three, so dense-three honesty determines the base value before the subtraction.

| Immediate subtrees of the root | Polynomial after division by \(K\) |
|---|---|
| Three leaves | \(1/2-T\) |
| Four leaves | \(T^2-3T+5/4\) |
| One leaf and the size-three bush | \(T^2-3T+9/8\) |
| Five leaves | \(-T^3+4T^2-6T+17/8\) |

These follow by applying the literal quadratic decoder to the classical RK4 head and its evaluation row. The determinant in the ordered monomial basis is \(-1/8\). Extension of the actual size-four source gives \(e_r\in S_5\) from \(BEQ'=-EQ+Q(a)e_r\), where \(Q=K^2\). Extension of that linear combination gives \(L=Be_r\in S_6\). Extension of \(EK\) and the rank-one relation \(BEK=EJK+\kappa L-JK(a)e_r\) similarly give \(EJK\in S_6\). The decoder correction in each extension has both endpoints zero and is already a short polynomial; the signed pair has equal profiles at these source grades.

For completeness, the true adjoint identity follows by comparing two actual families of rooted weights. For a normalized tree profile \(\mathbf F_t\) of size \(n\), scalar quadrature and the locations of the mirror and retained endpoint give, for \(j\ge1\) and \(n+j+1\le12\),
\[
 0=\mathbf b^{\mathsf T}T^j A\mathbf F_t
    -\mathbf b^{\mathsf T}\frac{T^{j+1}}{j+1}\mathbf F_t
   =D_j z(\mathbf F_t)+a^j\nu z(\mathbf F_t)
       +\frac{a^{j+1}}{j+1}\Delta(\mathbf F_t).
\]
Here \(T^j\) denotes diagonal entrywise multiplication, \(z\) is the compensated source, and \(\Delta\) is mirror value minus rough value. The first scalar equality follows from the order conditions for leaf marks of the extension and of the original tree, and polynomial integration by parts. At the decoder level the same integration by parts cancels the decoded polynomial. The terminal copy difference is multiplied by \(T_w^j=0\); the mirror contributes \(a^j\nu z\) and the displayed \(\Delta\) term. The assumed \(D_1=-a\nu\) forces \(\Delta=0\) through size ten. The actual formula for its extension, \(\Delta(\mathbf F_{[t]})=-n\nu z(\mathbf F_t)\), gives \(\nu S_9=0\). Thus taking \(j=5\) yields \(D_5 S_6=0\). In particular \(D_5\) must kill \(E(KP_3),EJK,e_r,L\) without choosing one representative tree for a direction.

## The fixed six-column calculation

Let \(W_{ij}=\lambda_i B_{ij}\), and \(D_{5,j}=\sum_i T_i^5W_{ij}-\lambda_j T_j^6/6\). On the rough coordinate \(D_5=0\) by the earned \(L\) moments, and on the retained endpoint it is zero by chronology. Choose
\[
 V\coloneqq L+c_1H+c_2EJK
\]
and \(h\in KP_2\) so \(V=Eh\) at the chronological first five honest nodes. For each interior honest node,
\[
 \frac{T_j-\zeta}{T_j-1}(V_j-h(T_j))=C_*P_5(T_j).
\]
The left hand side extends to a polynomial of degree at most five: the denominators of \(L\), \(H\), \(JK\), \(h\) cancel. Its value at \(\zeta\) is \(-A_*k_5(\zeta)\ne0\). Since the first five honest clocks avoid \(\zeta\), it follows that this interpolating system is nonsingular and \(C_*\ne0\). To see nonsingularity explicitly, in a homogeneous linear relation remove \(L\); after dividing by \(T-\zeta\) the remaining polynomial has degree at most four and five distinct zeros. The five functions \(H/(T-1),\,JK/(T-1)\), and the three basis functions of \(KP_2/(T-1)\) have degrees \(4,\le2,1,2,3\), with \(JK/(T-1)\) of nonzero constant term. They are independent.

On every permissible weighted tableau \(D_5 Eh=0\) already follows from the \(B\,E(KP_2)\) honesty equations, scalar precision through degree eleven, and the fifth \(L\) moment. On the last six honest donor columns the actual normalized entries \(\omega_{ij}=W_{ij}/\lambda_j\) are fixed: use the first \(\min(5,m)\) power rows in a column with \(m\) future recipients and add actual \(N\) for the six-recipient column. This is a square solve, and includes the retained endpoint among the recipients. All other columns are irrelevant in \(D_5(V-Eh)\) by the first-five interpolation and the two zero endpoint components. Consequently
\[
 \frac{D_5 V}{C_*\varepsilon}
   =-\sum_{j\ {\rm in\ last\ six}}
     \frac{f(T_j)}{k_5(T_j)(T_j-\zeta)P_6'(T_j)}
       \left(\sum_{i>j}\omega_{ij}T_i^5-\frac{T_j^6}{6}\right).
\]
In particular the right hand side is a fifth divided difference (with the sign shown) of the normalized fifth-adjoint numerator. This is **independent of all three weighted controls**, as opposed to the individual equation \(D_5H=0\). The nonzero scale \(C_*\varepsilon\) was proved above. The same formula supplies an exact scalar gate for another geometry, before any free weighted tap is fitted.

The separate outward replay `erk12-f5-terminal-zero-Jacobi-fifth-tail-invariant-20261204.py` (mpmath 1.3.0) certifies the fixed all-mixed quartic mesh and evaluates the displayed sum in \((11.73906,11.73908)\). Independently evaluating the full \(D_5V\) on one reconstruction gives \((-3.378852\cdot10^{-5},-3.378850\cdot10^{-5})\) and encloses the same exact scaled identity. The all-controls statement is supplied by the derivation, not by a sample or a numerical fit.
