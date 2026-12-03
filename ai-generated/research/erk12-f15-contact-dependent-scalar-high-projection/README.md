# Scalar mixed quartic and affine next paired condition on the dependent contact

These are exact algebraic reductions on the [dependent retained-contact architecture](../erk12-f15-contact-dependent-nineteen-eleven), keeping its original seven equations, raw chronology, individual weights, and actual high tap pivots. They form part of its [six further order-twelve conditions](../erk12-f15-contact-dependent-quartic-rank). Neither is an order claim or a zero of the remaining conditions.

## 1. The mixed quartic scalarizes modulo the two true safe quartics

Let \(N_4=(X-a)(X-b)(X-w)(X-1)\), \(W=K_9(X)(X-b)(X-1)\), and use the true \(\widehat I\), \(I\), \(\epsilon_{12},\epsilon_{13}\) as in the preceding construction. Write
\[
 P=K_5(X)(X-h)(X-e),\quad
 u=z-a+w,\quad H=(X-u)P,\quad
 q_1=he+(h+e)u,\quad q_0=-heu .
\]
Thus \(H=r_3+k r_2+q_1r_1+q_0r_0\) with the exact old mixed top coefficient \(k=\ell_7-[X^4]K_5\). It kills both earlier donors \(h,e\). The physical high correction for this combination is \(I_XH-K_9/9\) minus only a multiple of \(C_w\). The exact functional \(\widehat I(N_4 C_w)=0\) by its original scalar support. Consequently, if \(Q_i=\widehat I(N_4L_i)\), then
\[
               Q_3+k Q_2+q_1 Q_1+q_0 Q_0
                        =\widehat I(N_4(I_XH-K_9/9)).
\]
In particular the safe terms cannot silently be discarded off \(Q_0=Q_1=0\).

From the actual dependent raw block, with \(A=1-a,\ B=1-b,\ m_0=I(TK_9)\), one obtains
\[
 d_4v=\frac{m_0 B^2(A-B)(A+2B)}{5(3B-2A)}
      =-\frac{13(A+2B)}{45}\epsilon_{12}.
\]
The second equality uses the already-paid true third covariance, not an additional condition. The right side in the preceding display for the \(Q_i\) is
\(I(N_4 I_XH)-I(N_4K_9)/9+\epsilon_{12}(\ell_7/8-[X^8]K_9/9)\).
Use \(N_4K_9=(X-a)(X-w)W,\ I(W)=0,\ I(XW)=-\epsilon_{12}\), and put \(J=I(X^2W)\). Then \(I(N_4K_9)=J+(a+w)\epsilon_{12}\), and
\(\epsilon_{13}=(-[X^8]K_9+b+1)\epsilon_{12}-J\).
On substituting in the actual mixed quartic equation, the resulting scalar is
\[
 Q_{\mathrm{s}}=I(N_4 I_X H)+\frac{I(X^2 W)}5
                +\frac{-a+12b+12-5w}{45}\epsilon_{12}.
\]
Precisely \(Q_{\mathrm{s}}=Q_{\mathrm{mix}}+q_1Q_1+q_0Q_0\). Thus the mixed fourth condition is equivalent to \(Q_{\mathrm{s}}=0\) **after** both safe fourth conditions, and this reduction does not claim its unconditional equality to the mixed gate. For fixed \(a,b,w,h,e,z\) it adds a fourth scalar linear condition on \(K_5\) to the three original scalar equations. Both independent original recursions verify the uneliminated mixed fourth covariance on all 20 mixed size-seven trees, including their actual safe-correction coefficients.

## 2. The next paired read gives an exact affine \(z\) condition

Write \(\mathbf m(F)=(I(TX^jF))_{j=0}^2\) and \(U_c=(1,c,c^2)^{\mathsf T}\). The normalized moment vector of the true lower visible response is
\[
 \ell=-\frac{B^2}{A(3B-2A)}U_a+U_b .
\]
Indeed \(\mathbf m(L_{\rm vis})=\lambda_bBv_b\ell\) by the three original cardinal identities and the raw \(v\) ratios. The moment vector of \(P_\star=K_9/(X-w)=(X-z)P\) only uses its true nonterminal raw \(b,w\) responses; its \(a\) actuator is zero by original scalar support of \(P_\star\). Here \(V_w(P_\star)\ne0\) is the original \(w\) recipient pivot (and \(K_9'(w)\ne0\)). The source \(P\) kills \(h,e\), so its physical correction is \(L_P=I_X P-\text{(actual \(z\)-tap amplitude)} C_w\), with \(V_w(L_P)=0\). The earlier two \(\nu\) reads are paid, so \(\nu V(L_P)^{a,b}=\nu V(L_2)^{a,b}\).

Let \(\mathcal W\) be the invertible true \(3\times3\) raw Vandermonde with entries \(\lambda_i(1-c_i)c_i^j\) for \(i=a,b,w\), \(j=0,1,2\). If \(l=V(L_P)|_{a,b,w}\) and \(p=V(P_\star)|_{a,b,w}\), then \(l_w=p_a=0\), and \(\nu v^{a,b}=0\) with \(\nu_b\ne0\). Directly,
\[
 \begin{aligned}
 \det[\ell,\mathbf m(P_\star),\mathbf m(I_XP)]
   &=\frac{\det(\mathcal W)}{\lambda_bBv_b}\det[v,p,l]\\
   &=-\frac{\det(\mathcal W)\,p_w v_a}
             {\lambda_bBv_b\nu_b}\,\nu V(L_2)^{a,b}.
 \end{aligned}
\]
All guards are true individual quantities. This determinant therefore binds exactly the original \(\nu\) read of the size-nine unary on the safe size-eight bush, independent of the shape of \(H_a\). In particular the last paired requirement is precisely the affine equation
\[
         z\det[\ell,\mathbf m(P),\mathbf m(I_XP)]
          =\det[\ell,\mathbf m(XP),\mathbf m(I_XP)] .
\]
It is independent of \(w\) once the earlier \(K_5,a,b,h,e\) are fixed. Its slope is nonzero at the certified order-eleven point, but no global division by that slope has been made: vanishing slope with nonzero right side excludes, and both zero retains a separate possible case.

## Replay

Python 3, SymPy and python-flint with RK_RESEARCH_DIR set to the canonical ai-generated/research outside that tree. The code pins the exact existing order-eleven contact and does not alter it.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B verify.py | cmp - verify.log

The symbolic script checks the raw expression, the two exact scalar projections and the uneliminated determinant sign. The independent literal sweeps calculate the actual degree-twelve mixed covariance and next paired rooted values by both original recursions. In the old point the scalar mixed value is about \(5.84045\cdot10^{-8}\) (distinct from the unadjusted mixed quartic), with the true next paired value about \(-2.07974\cdot10^{-5}\).
