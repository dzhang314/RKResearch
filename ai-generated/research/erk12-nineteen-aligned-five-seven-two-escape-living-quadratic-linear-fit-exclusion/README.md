# The all-living paired two-escape chart has no linear quadratic-defect fit

**Theorem.** In the aligned real nineteen-stage full-spread two-escape chart with multiclock second adjoint, \(Bd\ne0,\ \dim BF_5=5\), the actual uniform dirty fit \(d_i=P(c_i)\) at nonzero \(d_i\) cannot be linear. The [remaining all-living paired marker chart](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-five-paired/README.md) therefore has a quadratic polynomial \(P\) of degree exactly two, coprime to the fixed \(D_5\), \(P(0)P(1)\ne0\). In that quadratic case each of the two paid physical scans with reflected or forward coordinate \(X\), first and second quiet scores \(p,a\), determines the monic coefficients of the fit in that coordinate:
\[
 P_*(X)=X^2-SX+R,\qquad
 S=\frac{3p^2}{2(2p-a)},\qquad R=\frac{ap^2}{2(2p-a)}.          \tag{1}
\]
In particular \(2p-a\ne0\), and this polynomial has two distinct real roots. The quadratic case is not excluded in this packet; the unrestricted real ERK12 interval remains **19–20**.

The proof uses the genuine paired prefix and exact scalar equations already established in the cited theorem, in both physical directions. We make no assumption that the transposed tableau has full order twelve.

## 1. The first clean primitive and the exact ratio equations

In either scan write \(X\) for its viewed clock, \(p,a\) for the first two distinct nonzero quiet scores, and \(t,u\) for its initial two distinct active clocks; the six retained physical positions are \(t,u,p,\mathrm{quiet}\ p,a,\mathrm{quiet}\ a\), with \(t,p,a\ne0\). The earlier exact comparison supplies \(p-2u\ne0\). The active ratio is \(\beta/h=L X/P_*(X)\) for a nonzero constant \(L\) and the chosen monic fit \(P_*\); all its active \(P_*\)-values and both quiet values \(P_*(p),P_*(a)\) are nonzero.

The [two-sided paired theorem](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-five-paired/README.md#3-genuine-low-scalar-primitives-in-the-transposed-direction) gives the genuine first quiet primitive
\[
                              J(XP_*)(p)=0 .
\]
Here \(J\) denotes the primitive from zero. The initial cardinal moment calibration and the first new active advance of the [paired comparison](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#3-three-forced-ratio-equations-have-no-solution) give the following three ratio equations, valid also for degree-one \(P_*\):
\[
 \begin{split}
 E_0&=-P_*(t)u(p-2u)-tP_*(u)(2t-p)=0,\\
 E_1&=-P_*(t)p^2(p-2u)
               -tP_*(p)[3p^2-4p(u+t)+6ut]=0,\\
 E_2&=-P_*(t)a^2(a-p)(p-2u)
               +tP_*(a)[tpu+((t-p)(p-2u)-pu)a]=0 .
 \end{split}                                                  \tag{2}
\]
These were obtained by the actual ratio \(\beta_t/h_t=-1/t\), substituting \(L=-P_*(t)/t^2\); the first two cardinal formulas at \(u,p\) and the affine primitive at the first new active \(a\) use only this proportionality and not the degree of \(P_*\). No denominator involving \(u\) is used. The fifth accessory marker also gives the true relation in each scan
\[
                   p^5D_5(a)=a^3(6a^2-15pa+10p^2)D_5(p),
 \qquad D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .           \tag{3}
\]
Both \(D_5(p),D_5(a)\) are nonzero.

## 2. A linear fit forces the second clean clock to be doubled

For a monic linear \(P_*(X)=X-\rho\), the first quiet primitive is
\(p^3/3-\rho p^2/2=0\). Since \(p\ne0\), \(\rho=2p/3\).
Substitute this relation into (2). Exact expansion gives
\[
          E_0=-\frac23(t-u)F_0,\qquad
          E_1=\frac23 p(p-t)F_0,\qquad
          E_2=(t-a) F_2/3,
\]
where
\[
 \begin{split}
 F_0={}&p^2-2p(t+u)+3tu,\\
 F_2={}&-2a^2p^2+3a^2pt+4a^2pu-6a^2tu
                      +2ap^3-2ap^2t-4ap^2u+7aptu-2p^2tu .
 \end{split}
\]
All three differences \(t-u,p-t,t-a\) are nonzero by the actual distinct active labels, so \(F_0=F_2=0\).
The two expressions are affine in \(u\). Their common-zero coefficient determinant is the following exact resultant:
\[
              0=pt(2p-a)[(3t-2p)a+p^2-2pt].
\]
This is a determinant necessity for the actual values; it does not assume the leading coefficients survive an arbitrary specialization. The first equation \(F_0=0\) gives
\((3t-2p)u=2pt-p^2\). Accordingly the last displayed factor is \((3t-2p)(a-u)\). It is nonzero: the latter clock difference is an actual active distinctness, and \(3t-2p=3P_*(t)\ne0\). Because \(p,t\ne0\), it follows that
\[
                                 a=2p .                       \tag{4}
\]
This is a real statement in either physical scan, not a claim about the sorted order of the numerical clocks.

## 3. The two opposed markers give an impossible fixed polynomial pair

Substitute (4) into the paid marker equation (3) and cancel the nonzero \(p^5\):
\[
                   D_5(2p)=32D_5(p).
\]
The leading terms cancel, leaving the fixed quartic
\[
                    E(X)=5280X^4-7200X^3+3360X^2-600X+31.
\]
Thus \(E(p_f)=E(p_r)=0\) for the actual first quiet viewed clocks in the forward and reverse physical scans.

If the forward monic linear fit is \(X-\rho\), then the reverse monic fit is \(X-(1-\rho)\), since reflection replaces \(c\) by \(1-c\). Both first primitives give
\[
                         p_f=3\rho/2,\qquad
                         p_r=3(1-\rho)/2 .
\]
In particular \(p_f+p_r=3/2\), regardless of the signs or locations of these clocks. But the exact reflected quartic
\[
          E(3/2-X)
              =5280X^4-24480X^3+42240X^2-32160X+9121
\]
is coprime to \(E\): their integer resultant is
\(11563302360974998162636800000\ne0\).
This contradicts the actual two roots. The entire linear fit is excluded.

## 4. In the quadratic case the two quiet scores determine the monic fit

Write now \(P_*(X)=X^2-SX+R\). Since its constant term is nonzero, \(R\ne0\). The first quiet primitive gives
\[
                         3p^2-4pS+6R=0 .                    \tag{5}
\]
As in the earlier exact quadratic ratio calculation, the first and third equations of (2), after division only by distinctness factors, have common-root determinant
\[
 0=t(ap^2-apS+2aR-pR)
       [(-ap+2aS-2R)t+R(p-2a)] .
\]
The actual first equation, divided by \(t-u\ne0\), is
\[
         R(p-2t)+u[(-p+2S)t-2R]=0.
\]
Thus the square-bracketed factor in the determinant is
\((a-u)[(-p+2S)t-2R]\).
The second factor here cannot vanish: otherwise the first equation gives \(t=p/2\) (because \(R\ne0\)), and substituting this into the zero factor gives \(R=p(2S-p)/4\), which makes \(P_*(t)=0\), an actual forbidden active reading. Also \(a-u\ne0,\ t\ne0\). Hence the remaining fixed factor vanishes:
\[
                           a(p^2-pS+2R)=pR.
\]
Using (5), its parentheses equal \(pS/3\). Since \(p,R\ne0\), it follows that \(S\ne0\) and \(a=3R/S\). Then (5) gives precisely (1), including \(2p-a\ne0\). Its discriminant is
\[
          S^2-4R=
           \frac{p^2\bigl(8(a-p)^2+p^2\bigr)}{4(2p-a)^2}>0 .
\]
This is a genuine two-real-root conclusion, not a claim that either root belongs to the fixed Lobatto set (indeed the previous coprimality excludes that). In the opposite scan the coefficients are \(S'=2-S,\ R'=1-S+R\); both paired-clock values are therefore constrained by their own instance of (1) and (3).

The attached exact scalar checker verifies the factored linear ratio equations, the linear determinant, the integer quartic/resultant, and the quadratic coefficient/discriminant identities. The chronology and grade arguments are those of the pinned original paired theorem. No native Lean result is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
