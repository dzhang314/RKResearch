# Balanced opposite doubled endpoints: two true star openings are impossible

Assume a strict ten-stage SDIRK method over a characteristic-zero field, of ordinary order at least eight, all literal quadratic defects nonzero, and exactly eight distinct labels. The two physical endpoints are the two distinct D labels \(-h,h\) in centered diagonal-one coordinates. Each literal end triple sees only its first D, with two later S, and both phases are true stars. This packet excludes that chart for either allowed degree of \(M\). It does not exclude stars mixed with true arithmetic or shared D endpoints.

From the [opposite endpoint ingress](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md) \(h=m-1\ne0\), \(F/B=\sigma t\) with
\[
 \sigma=\frac{h^2-3m^2/5}{L_4(h)}\ne0,\quad
 R=6m^2/7+1/\sigma-h^2,\quad
 D=t^2-h^2,\quad N=-\sigma t(t^2-R).
\]
The previously excluded \(F=0\) chart is not used here. All stated formulas admit either repeated roots of this projection or a canceled doubled-site pure aggregate when the actual hypotheses permit it.

## Two exact star-pair graph identities

Put \(a=h-1\), \(S=2a\), and \(H=R-S^2\). Let \(p,q\) be the two singleton clock products in the front and rear star pairs. Their sums are \(-S,S\), respectively, from the true local star offsets \(v,2-v\) and physical reflection. Their respective normalized star levels are \(\kappa_f/2,\kappa_r/2\), where \(\kappa_f=2-a^2+p,\ \kappa_r=2-a^2+q\). Write \(g=\kappa_f/2\), and let \(r=\lambda\kappa_r/2\) be the original rear level under the true scale \(\lambda\ne0\). Both \(g,r\ne0\). The two star orders yield the same pair sums and products, with no row permutation assumed.

If the sum/product of a measured same-level pair are \(s_0,p_0\), and its common original defect is \(z\), then the cubic \(N-zM\) has those two distinct roots and its third root is \(-s_0\), by its zero quadratic coefficient. Comparing with \(-\sigma(t^2-s_0t+p_0)(t+s_0)\) gives
\[
               zM(0)=\sigma p_0 s_0,\qquad zM'=\sigma(H+p_0)
\]
for either of our two pairs. Since \(M,N\) are coprime and \(N(0)=0\), \(M(0)\ne0\). Hence \(S,p,q\ne0\), and comparing the two pairs gives
\[
       r=-qg/p,\qquad (p+q)H+2pq=0.
\]
The latter forces \(H\ne0\), \(H+2p\ne0\) (otherwise \(Hp=0\)), and \(p+q\ne0\), so \(q=-Hp/(H+2p)\) and \(g-r\ne0\). All these guards follow from actual data, not generic rank. In particular
\[
       \lambda=\frac{H(u+p)}{uH+(2u-H)p},\qquad u=2-a^2,
\]
where the numerator and denominator are nonzero by \(H,\kappa_f,\kappa_r,H+2p\ne0\). This formula has not excluded \(\lambda=1\) or \(-1\) in the linear-denominator chart.

## Constant denominator: one exact field and the literal fourth

If \(M'=0\), then \(p=q=-H\), the two S-pair polynomials are \(P_f=t^2+St+p,\ P_r=t^2-St+p\) and \(\lambda=-1\). The four observed S clocks are distinct physical labels (the two pair polynomials have no common root because \(S,p\ne0\)). Their actual defects are \(g\) at the front, \(-g\) at the rear. The polynomial singleton graph is \(G(t)=K t(t^2-R)\), with \(K=\kappa_f/(2Sp)\ne0\). The two outer D measurements are \(1/2,-1/2\). By the even \(L_4\) and the paid \(U\) equation at reflected D and S observations, \(A_2(t)+A_2(-t)=0\) at \(t=h\) and at any one observed S. Their squares differ by physical role, so the even quadratic part vanishes identically. Thus \(A_2=A_1t\), and the front pair U difference and front endpoint give
\[
        A_1=-\frac{S(S^2-2p-6m^2/7)}{g},\qquad
        B=4L_4(h)+2h A_1.
\]
The front pair's constant U remainder now gives a single paid univariate equation:
\[
      p^2+p(6m^2/7-S^2)+3m^4/35-Bg^2=0.
\]
Its guarded numerator is one irreducible degree-eight \(h\) factor. All real role guards, including \(B\ne0\) and distinct D-copy residuals, are supported by actual geometry. The same pair data and polynomial do not leave a sign choice for the genuine fourth test.

Indeed with literal front offset \(y=t+h\), the first three defects agree with \(T_2(y)=1/2+y-y^2/2\). Its primitive from \(y=-1\) is \(JT_2=y/2+y^2/2-y^3/6-1/6\). The ordinary primitive factor on \(\mathbf g-T_2\) is
\[
      Q_{\rm aff}(y)=-1/3+(\kappa_f+4)y/(3\kappa_f).
\]
This follows from the literal first and second reads, and the exact identity \(2JT_2(y)+\kappa(y)/3=y(\kappa(y)+4)/3\) proves the same third read in either star order. The true fourth diagonal therefore requires
\[
       (Q_{\rm aff}(y)-1)g_4-(JT_2-T_2)(y)=0 .
\]
The fourth could be the spare D at either \(-h,h\), or one of two unobserved S. At \(-h\) the nonzero \(Q_{\rm aff}(0)-1=-4/3\) forbids the spare actual distinct D residual; at \(h\) the spare residual \(2L_4(h)/B\) fails the fourth equation in the exact degree-eight coefficient field. Both are checked independently in the replay. For a new S, substitute \(G\) into the fourth equation and into the nodal polynomial \(L_4-G(A_2+BG)\). Remove the four known S factors \(P_f P_r\) from the latter exactly. The remaining quadratic has unit gcd with the fourth polynomial in the exact degree-eight field. This exhausts the fourth position without any root choice.

## Linear denominator: true trace factor and exact endpoint equations

If \(M'\ne0\), the true \(H+p\) is nonzero since \(gM'=\sigma(H+p)\). Put \(C=3m^4/35,\ D_*=S^2-6m^2/7\), and \(A_2=a_0+a_1t+a_2t^2\). The two observed U remainders are precisely
\[
\begin{array}{ll}
 g(a_1-Sa_2)=-S(D_*-2p),&r(a_1+Sa_2)=S(D_*-2q),\\
 g(a_0-pa_2+Bg)=p^2-D_*p+C,&
 r(a_0-qa_2+Br)=q^2-D_*q+C.
\end{array}
\]
The first two determine \(a_1,a_2\) since \(S,g,r\) are nonzero; the last two determine \(B,a_0\) with nonzero difference pivot \(g-r\). Thus no rank-zero branch was ignored. The explicit solution, independently verified by symbolic exact substitution, is
\[
 \begin{split}
    gH\,a_0 &= 2C(H+p),&gH\,a_1&=Sp(D_*+2H),&
    gH\,a_2&=D_*(H+p),\\
    g^2H B&=p^2(H+D_*)-C(H+2p).
 \end{split}
\]
Because \(D_3=D M+\sigma tA_2\), the original odd coefficients are \(d_3=M'+\sigma a_2,\ d_1=-h^2M'+\sigma a_0\). Thus substituting in the [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md) gives a common factor \((H+p)/(gH)\), genuine and nonzero. After canceling it, the trace depends only on \(h\):
\[
\begin{split}
0={}&(10-5m/3)\sigma(H+D_*)
 +(10-10m/9)\sigma(2C-h^2H)/m^2\\
 &-\frac{35}{12m^4}
     \left[2C(6-m)+m^2(6-5m/3)D_*\right].
\end{split}
\]
Its guarded numerator is one irreducible degree-seven \(h\) factor.

The two actual endpoint D equations for defects \(1/2,\lambda/2\) are
\[
       L_4(h)-A_2(-h)/2-B/4=0,\qquad
       L_4(h)-\lambda A_2(h)/2-\lambda^2 B/4=0.
\]
Using the recovered \(A_2,B,\lambda\), clear only the true scaled denominators. Both equations are quadratic in \(p\) in the exact degree-seven field, and have a joint **unit gcd before any pair or scale guard stripping**. Thus one need not decide whether a root of that trace polynomial could have any special scale, S-pair collision, or D pure-mass cancellation. The proof only uses the true guards described above, and no excluded placement of a repeated root of \(N\).

Run **SYMPY_GROUND_TYPES=flint python check_constant.py** and **SYMPY_GROUND_TYPES=flint python check_linear.py** (SymPy 1.14, Python-FLINT 0.8). The tests use exact rational polynomial arithmetic followed by exact finite coefficient quotient fields; all field extensions are covered. The proof is not an end-to-end Lean theorem and does not change the overall stage bound.
