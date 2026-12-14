# A unique zero quadratic defect at the strict SDIRK10 floor must be central

**Theorem.** Over a characteristic-zero field, if a fifteen-stage strict SDIRK tableau has rooted-tree order at least ten and exactly one vanishing quadratic stage defect, that defect is at **physical row eight**. There is no assumption on output signs, the number of distinct abscissae, or their numerical order.

The [singleton reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md) puts the zero in rows six through ten and justifies reversal by weighted transpose. The [six-stage prefix obstruction](../sdirk-ten-fifteen-singleton-row-ten/README.md) excludes rows six and ten. It remains to exclude a clean seventh stage in either chronology. The [star exclusion](../sdirk-ten-fifteen-star-exclusion/README.md) leaves only an arithmetic opening there.

The argument below is a written proof with exact arithmetic, not a Lean certificate. It does not rule out a central zero, or tableaux with no zero defect. The unrestricted real interval remains **15–17**.

## 1. Two ways to compute a stage

Subtract the quadratic through the opening three pairs. The resulting column vanishes on those rows. The action of a strictly lower triangular matrix on this column can now be computed both from polynomial interpolation and from its short list of predecessors. The clean stage determines the moments needed to compare those computations.

In the chronology with clean row seven use the notation of the star exclusion: \(a\) is the clean Gauss node, \(\gamma\) its half-weight, \(X=c/\gamma-1,\ Z=2g/\gamma^2,\ N=A/\gamma-I\). Polynomials acted on by a matrix denote evaluated columns. Scalar representatives use the primitive \(\mathcal J\) from \(-1\) **minus the identity**. Let \(r\) be the degree-four scalar polynomial of (6) there; any nonzero scalar multiple works.
\[
 u\coloneqq X_2,\quad s\coloneqq X_4,\quad t\coloneqq X_5,\quad w\coloneqq X_6,\quad
 h\coloneqq1+2u-u^2,\quad d\coloneqq u^3-4u^2-u+2 .
 \tag{1}
\]
The arithmetic opening has clocks \(0,u,2u\), with \(uhd\ne0\). By (12)–(13) of the singleton reduction its pairs lie on
\[
 f(X)\coloneqq1+\alpha X+\beta X^2,\qquad
 \alpha\coloneqq 2(u-2)(u^2+u-1)/d,\quad \beta\coloneqq-(u-2)(u-1)^2/d.
 \tag{2}
\]
Define
\[
 \Delta\coloneqq Z-f(X),\quad p\coloneqq N\Delta,\quad q\coloneqq Np,\qquad
 j\coloneqq\mathcal J f,\quad k\coloneqq\mathcal J j .
 \tag{3}
\]
The columns have representatives \(-f,-j,-k\). Substituting the actual primitive formulas gives
\[
 p=\eta(X)Z-j(X),\qquad
 \eta(X)\coloneqq X/h-\alpha/2-\beta(X-1+X/h)/3 .
 \tag{4}
\]

At \(b\coloneqq a/\gamma-1\), use the six scalar moments and one additional primitive
\[
 m_i\coloneqq[\mathcal J(X^i f)](b)\ (i\le2),\quad
 n_i\coloneqq[\mathcal J(X^i j)](b)\ (i\le1),\quad
 e\coloneqq(\mathcal J k)(b),\quad g_*\coloneqq[\mathcal J^2(Xf)](b),\quad
 W\coloneqq g_*-sn_0 .
 \tag{5}
\]
All inputs are within the clean grade-five budget. Writing \(\lambda_i\coloneqq-N_{7i}\), exactness gives
\[
 m_i=\sum_{\ell=4}^6\lambda_\ell X_\ell^i\Delta_\ell,\quad
 n_i=\sum_{\ell=4}^6\lambda_\ell X_\ell^i p_\ell,\quad
 e=\lambda_6 N_{65}p_5,\quad W=\lambda_6 N_{65}(t-s)\Delta_5 .
 \tag{6}
\]
For the last equality apply the clean row of \(-N\) to \(N(X\Delta)-sp\), which vanishes through row five.

Assume \(\Delta_4\ne0\). This follows from (6) when \(e\ne0\); we check it separately when \(e=0\). By the same interpolation argument as in the star proof, every pure grade-four column vanishing on the opening is a multiple of \(Z\Delta\): substitute \(Z=f(X)\) into the quotient by \(Z\) on the three distinct clocks. Apply this to \((XN-NX-(I+N)^2)\Delta\). Its fourth entry is \(-\Delta_4\). Consequently
\[
 N(X\Delta)=(X-2)p-q+\Delta(Z/Z_4-1),\qquad
 \Delta_5(Z_5/Z_4-1)=(s-t+2)p_5 .
 \tag{7}
\]

## 2. The fourth clock is a common root of three polynomials

For now assume \(u\notin\{1,2\}\). The five columns \(f,Xf,X^2f,j,Xj\) form a basis of degree at most four: after scaling by \(120d\), their determinant is
\[
 11059200000\,u^6(u-1)^4(u-2)^2(4u^3-12u^2+3u+2).
\]
The last factor cannot vanish since \(Z_3=h(4u^3-12u^2+3u+2)/d\ne0\). Write
\[
 K_0 f+V_0 j=r,\qquad K_1 f+V_1 j=k,\qquad
 \deg K_i\le2,\quad \deg V_i\le1.
 \tag{8}
\]
On rows one through six,
\[
 K_i(X)\Delta+V_i(X)p-iq=K_i(s) Z\Delta/Z_4 .
 \tag{9}
\]
For \(i=1\) the left side is pure. For \(i=0\) its representative is \(-r\), so add the grade-four column supported at row seven with representative \(r\), supplied by (3) of the singleton reduction. Interpolate and compare the fourth entries.

Suppose first \(e\ne0\), so \(p_5\ne0\). By (6), \(Wp_5=(t-s)e\Delta_5\). In row five of (9) use (7), factor \(K_i(t)-K_i(s)\) and divide by \(p_5\). Writing \(K_{i,\ell}\) for the coefficient of \(X^\ell\) and likewise for \(V_i\), the two equations become
\[
 \begin{aligned}
 0&=A_i(t-s-2)+B_i,\\
 A_i&\coloneqq K_{i,2}W+(V_{i,1}+K_i(s))e,\\
 B_i&\coloneqq[K_{i,1}+2(s+1)K_{i,2}]W+V_i(s+2)e.
 \end{aligned}
 \tag{10}
\]
Thus \(C(s)\coloneqq A_0B_1-A_1B_0\) vanishes. It has degree at most three, since the quadratic coefficients of both rows are proportional to \((e,-2n_0)\).

For two independent checks of the primitive formula (4), use the following common identity. At a stage with clock \(x\) and defect \(z\), suppose \(Yp_i=R\Delta_i\) and \(Yz=(Y+L)Z_4\). Then (4) and \(\eta(s)Z_4=j(s)\) imply
\[
 \mathcal Q(x,Y,R,L)\coloneqq
 [Y\eta(x)-R](Y+L)j(s)-Y[Yj(x)-Rf(x)]\eta(s)=0 .
 \tag{11}
\]
No division by \(Y\) is used. Apply (11) at rows five and six:
\[
\begin{array}{c|ccc}
 x&Y&R&L\\ \hline
 t&W&(t-s)e&(s-t+2)(t-s)e\\
 w&H&(w-s)(n_1-tn_0)&(s-w+2)R+(e+W)(w-s)(w-t)
\end{array}
\qquad H\coloneqq m_2-(s+t)m_1+st m_0 .
 \tag{12}
\]
For row five multiply (7) by \((t-s)e\) and use \(p_5\ne0\). For row six the entries \(Y,R\) are respectively \(\Delta_6,p_6\) multiplied by \(\lambda_6(w-s)(w-t)\). Substitute \(\lambda_6N(X\Delta)_6=s\lambda_6p_6+W\) into (7) to obtain \(L\).

To eliminate \(w\), multiply \(Wp_5=(t-s)e\Delta_5\) by \(\lambda_5(t-w)\) and use (6):
\[
 w[Wn_0+e(sm_0-m_1)]=Wn_1-e(m_2-sm_1).
 \tag{13}
\]
For \(Q_5(s)\) substitute the numerator-denominator pair \(((s+2)A_0-B_0,A_0)\) for \(t\) in row five of (11)–(12), homogenizing to degree three. For \(Q_6(s)\) use \(((s+2)A_1-B_1,A_1)\) for \(t\) and the pair in (13) for \(w\), homogenizing to degrees two and three respectively. Both equations still hold if either pair is zero. This choice of different rows prevents a degeneracy of just one row from appearing in both resultants.

The two resultants in \(s\) of \(C\) against \(Q_5,Q_6\) must therefore vanish. After the allowed row scalings and removal of \(4u^3-12u^2+3u+2\) from \(C\), **their only common factors are supported on**
\[
             u(u-1)(u-2)e=0 .
 \tag{14}
\]
The exact calculation below proves this over the Gauss coefficient fields, so it excludes every remaining gap in this case, not just integral or rational ones.

## 3. The vanishing terminal moment

Suppose \(e=0\), still with \(u\notin\{1,2\}\). The cubic \(\eta f-j\) vanishes at the opening clocks. Its leading coefficient is \(2u^3(u-2)(u-1)^2/(3hd^2)\ne0\). Hence \(p_\ell=\Delta_\ell=0\) would repeat an opening pair. This proves \(\Delta_4\ne0\).

If \(p_5=0\), then \(\Delta_5\ne0\) and (7) gives \(Z_5=Z_4\), so \(t\ne s\). The equalities \(K_i(t)=K_i(s)\) contradict the checked nonzero determinant of the linear and quadratic coefficients of \(K_0,K_1\). Thus \(p_5\ne0\), and (6) forces \(W=0\), so \(s=g_*/n_0\) with \(n_0\ne0\). Put
\[
 D_i\coloneqq K_{i,1}+(s+t)K_{i,2},\quad
 B_i^*\coloneqq V_i(t)-(s-t+2)K_i(s),\quad
 A^*\coloneqq(t-s)D_0 .
 \tag{15}
\]
Row five of (9) says \((t-s)D_i\Delta_5+B_i^*p_5=0\). The replay checks \(B_0^*\ne0\) at \(t=s\), so \(t\ne s\). The two equations imply \(D_0 B_1^*-D_1 B_0^*=0\). In (11) use \(x=t,\ Y=-B_0^*,\ R=A^*,\ L=(s-t+2)A^*\); this is valid by the first row and (7), since \(p_5\ne0\). The resulting polynomials of degrees two and five in \(t\) have nonzero resultant at every root of the terminal cubic.

## 4. The two linear graphs

For \(u=1,2\), respectively, the opening graph is \(f=1+X,1\). The replay checks \(e\ne0\), so \(\Delta_4p_5\ne0\). In (4) one obtains \(p=A(X)\Delta\) with \(A(X)\coloneqq(X-(2-u))/h\). Thus \(s=2-u,\ t\ne s,\ \Delta_5\ne0\).

Here (8) is singular. Use the two grade-four identities on the actual pairs instead. Write \(v\coloneqq Z_4,\ y\coloneqq Z/v,\ U(X)\coloneqq X(X-u)(X-2u)\). Let \(U_0\) interpolate \(r/f\) at the three opening clocks. On all six dirty rows,
\[
 \begin{aligned}
 0&=r(X)-Z U_0(X)+U_0(s)y\Delta,\\
 0&=X^3-(X^4-1)/4+3u N(X^2)-2u^2 NX-ZP_u(X)-a_u y\Delta+NU .
 \end{aligned}
 \tag{16}
\]
The first is the degree-four clean-coordinate relation of the singleton reduction: interpolate the quotient on the opening and compare at the repeated clock \(s\). For the second, interpolate the pure grade-four column \(X^3+NX^3-(X^4-1)/4\), using \(NX^3=3uN(X^2)-2u^2 NX+NU\). At the first three clocks and at row four, \(NU=0\). Substituting \(2NX=Z-\kappa(X)\), \(3N(X^2)=(X-1)(Z-\kappa(X))+X(Z/h-1)\), where \(\kappa(X)=1+2X-X^2\), gives
\[
 (P_1,a_1)=((2X^2-X+1)/4,-1),\qquad
 (P_2,a_2)=(X^2+1/4,-25/4).
\]
These are the local identities from the [exceptional opening argument](../sdirk-ten-fifteen-singleton-exceptional-openings/README.md); no seven-clock polynomial is used.

Let \(k_*(X)\coloneqq1+(s-X+2)A(X)\). At row five, (7) gives \(y=k_*(t)\ne0\), and \(NU=0\). Both equations (16) are affine in \(v\). Divide the second by \(t-s\). Eliminating \(v\) now gives a degree-seven polynomial divisible by \(k_*(t)U(t)\). Indeed both linear coefficients contain \(k_*\); at \(t=s\) the first equation is identically zero, and at either other opening clock both hold with \(Z=f(t)\). At those other clocks the coefficient of \(v\) in the second is nonzero, forcing \(\Delta_5=0\), impossible. Thus the remaining **quadratic** must vanish. On it the second equation determines \(v\).

Finally \(H\ne0\) on this quadratic by the replay. Hence \(w\ne s,t\) and \(\Delta_6\ne0\). By (6)–(7) and \(p=A(X)\Delta\), at row six
\[
 M\coloneqq q_6/\Delta_6=e(w-s)(w-t)/H,\quad
 y=k_*(w)+(1+h)M,\qquad
 (NU)_6=\frac{M\Delta_6 U(t)}{A(t)\Delta_5}.
 \tag{17}
\]
Both equations (16) are now quartics in \(w\) with the two known roots \(s,t\), which would repeat previously used pairs. The remaining quadratics have nonzero resultant at every root of the fifth-clock quadratic. This excludes both graphs.

## Exact replay and characteristic-zero transfer

Use Python 3 with SymPy (tested with 1.14.0). Run `sha256sum -c SHA256SUMS`, `python3 ../../tools/verify-inputs-v1.py .` and `python3 -B check.py | diff - exact-replay.log`. The verifier and inputs are pinned at `SOURCE-REVISION`.

* The main calculation uses exact integers with \(\theta=42a-21\), either zero or satisfying \(\theta^4-490\theta^2+46305=0\). This quartic is irreducible: the quadratic in \(\theta^2\) is irreducible and the norm 46305 is not a square. The code uses \(50400\gamma=7168\) centrally and \(7693-13\theta^2\) otherwise, checking the defining primitive at the endpoint. It scales \(f,j,k\) by \(120d\), computes (8) by adjugates up to row scalars, and removes only rational content or factors already proved nonzero. The code checks those factors exactly.
* The cleared bidegrees in \((s,u)\) of \(C,Q_5,Q_6\) are \((3,12),(10,41),(12,44)\). The two resultant degrees in \(u\) are at most 243 and 276. The replay reconstructs them by exact Newton interpolation at that many plus one integers and checks two more values. Each evaluation uses multiplication modulo the cubic, with its leading coefficient restored to the appropriate power. This is polynomial reconstruction, not a parameter search.
* The code **divides both resultants exactly** by \(u^{30}(u-1)^{20}(u-2)^{10}\) and fourteen powers of the cleared \(e\), up to nonzero rational content. The remaining polynomials of degrees 141 and 174 are coprime modulo 1997 at every Gauss reduction, with the first degree preserved. Thus their resultant cannot vanish in characteristic zero. This exact division before reduction is essential: a mere modular common-factor list would not prove (14).
* For §3 the terminal cubic has unit leading coefficient at the same split prime. The guard polynomials and final resultant are units modulo the whole cubic by coprimality. For §4 the fifth-clock polynomial has unit quadratic leading coefficient and the guards and final resultant are units on its entire quotient, at 313 and 1997 independently. The factors removed in §4 follow from the stated identities, not just modular division. In both cases the monic Gauss polynomial and unit leading coefficients ensure integrality locally of the algebraic roots used in these tests. The final resultant has no need to reduce an unknown tableau coefficient or an unguarded clock.
