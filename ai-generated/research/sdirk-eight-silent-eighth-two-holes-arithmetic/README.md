# Arithmetic front closes the two-ordinary-hole chart

Take the same characteristic-zero ten-stage strict SDIRK8 saturation as in the [star two-hole proof](../sdirk-eight-silent-eighth-two-holes/README.md): stages 2–10 have distinct clocks, only first has nonzero quadratic defect and is ordinarily and reversely silent, physical eighth is the only other ordinarily silent stage and is reverse-live. Let \(\deg T=2\) and \(S=(X-\rho)\ell_4+\eta\ell_3\) be genuinely quintic with \(\eta\ne0\) in common scale. **A quadratic common factor is impossible also in the arithmetic front. Thus both physical front phases have \(\deg\gcd(S,T)\le1\).** The two branches below distinguish a true ordinary fifth hole from a physical fifth which is not a hole. Neither requires a nonzero terminal amplitude pivot.

## True cubic and a terminal multiplier that is allowed to vanish

Assume instead \(T\mid S\), and put \(H=S/T\), a cubic polynomial. By the [physical common-root localization](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/COMMON-ROOT-LOCALIZATION.md), the two factors correspond to distinct ordinary holes at stages 4–7. The [actual fourth-hole closure](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md) removes stage four. On nonholes the [original mixed read](../sdirk-eight-silent-one-nine-site-pade/README.md) gives \(H(c_i)=h_i\); the actual amplitude is zero at either hole and must **not** be replaced by \(H(c_i)\).

Write \(g=\gamma\ne0,\ s=c_4/g,\ y=c_5/g,\ 2t^2=1\). The true arithmetic front clocks are \(a=g(2+2t), b=g(3+4t)\). Use the [paid arithmetic fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) with its genuine cubic \(H_4(Y)\) for the first three nonhole amplitudes. Put
\[
 P(X)=(X-a)(X-b)(X-gs),\quad H_0(X)=g^3H_4(X/g),\quad
 p(y)=(y-a/g)(y-b/g)(y-s).
\]
These are polynomials since \(H_4\) is cubic and the two normalized early clocks are fixed. The physical cubic \(H\) therefore satisfies the **polynomial identity** \(g^3H(X)=H_0(X)+\sigma P(X)\) for a scalar \(\sigma\) because the cubics coincide at those three true distinct heads after subtraction. This uses only physical stages 2–4.

The [actual silent-eighth law](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap) gives \(x=c_{10}=1-g, c=c_9=x-gu, c_8=2c-x\), \(u^3-4u^2-u+2=0\), \(k=1+2u-u^2\ne0\), \(2h_9=kh_{10}\), and \(w_9/w_{10}=k\). Put
\[
 A=2P(c)-kP(x),\quad B=2H_0(c)-kH_0(x),\qquad
 \bar H(X)=[A H_0(X)-B P(X)]/g .
\]
The rear sites are nonholes, so \(A\sigma+B=0\) and \(\bar H=A g^2 H\). Here \(A=0\) is completely legal: in that case both \(B,\bar H\) vanish at the physical parameters. The division by \(g\) is an exact polynomial quotient in the coefficient algebra: at \(g=0\), \(P=X^3\), \(H_0=[Y^3]H_4\,X^3\), \(c=x=1\) and the numerator vanishes identically. The replay multiplies the quotient back. We never invert \(A\), a moment, an unknown hole slope or a reduced clock difference.

Set \(m_i=I(X^i\bar H),\ i=0,\ldots,4\), \(I(X^j)=1/(j+1)\), and \(K=\det(m_{i+j})_{0\le i,j\le2}\). This polynomial has bidegree \((15,3)\) in \((g,s)\). It must vanish: the three [paid equations](../sdirk-eight-silent-one-nine-site-pade/README.md#three-scalar-numerators) \(I(X^j S)=0\), \(j=0,1,2\), apply to \(T\bar H=A g^2 S\). This argument works even if \(A=0\).

Below \(J,\Lambda,E_A,P_A,Q_5\) are the actual fifth-graph polynomials from the cited packet: \(\delta=h_5-H_4(y)\) satisfies
\[
 J\delta+\Lambda p(y)=0,\quad E_A\delta+ p(y)P_A=0,\quad Q_5(y)=0,
 \qquad \Lambda=(729/56-129t/7)(s+y-6-4t).
\]
The first relation is written explicitly in the [arithmetic cross packet](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero/README.md). The last follows by the two paid graph equations, the true pivot \(D(s)\ne0\) proved in the fifth-graph packet, and the actual earlier-clock differences. The new proof does not need to assume \(J\ne0\).

## 1. Physical fifth is not a hole

Both actual roots of \(T\) are now \(c_6,c_7\). Dividing the [nine-site reverse cardinal](../sdirk-eight-silent-one-nine-site-pade/README.md) at the true rear **nonholes only**, as in the star proof, gives
\[
 W=kP(c)(c-gy)+2P(x)(x-gy)=N-Vy=0 .
\]
Indeed the four nonhole heads are now the roots of \(P(X)(X-gy)\); the two consecutive rear gaps supply the coefficient 2. The cubic through the three earlier heads may now also be read at physical fifth, giving \(\delta=\sigma p(y)\). The true distinctness of \(c_5\) from those three preceding clocks gives \(p(y)\ne0\), hence \(J\sigma+\Lambda=0\). Along with the terminal relation this yields \(JB-\Lambda A=0\) with **neither** multiplier inverted.

For a polynomial \(F=\sum F_i y^i\) of nominal degree \(d\), use \(F^\#=\sum F_i N^iV^{d-i}\). From \(N=Vy\), any true zero of \(F\) gives \(F^\#=0\), even if a projected leading coefficient vanishes. Form \(L=Q_5^\#\), \(R=(JB-\Lambda A)^\#\); the respective \((g,s)\) degrees are \((12,4),(7,4)\). The exact resultant \(\operatorname{Res}_s(L,R)\) has degree 76 in \(g\) and is divisible by exactly \(g^{12}\). Only that *original-field* factor is canceled, using strictness. The resulting degree-64 polynomial and \(\operatorname{Res}_s(L,K)\), degree at most \(3\cdot12+4\cdot15=96\), must both vanish at the diagonal. Their reductions at \((p,t,u)=(193,167,88)\) have full degrees 64 and 96, leading coefficients 102 and 135, and gcd one.

## 2. Physical fifth is a hole

Now \(q=gy\) is an actual root of \(T\) and \(h_5=0\); write the other root as \(r\) (stage six or seven, **not interchanged**). The two actual graph equations give
\[
 C=-JH_4(y)+\Lambda p(y)=0,\qquad
 F=E_A H_4(y)-p(y)P_A=0 .
\]
This argument does not use \(H(q)\), a terminal ratio at fifth, or a choice of the other root. For \(n_i=m_{i+1}-q m_i\) the exact factorization \(T\propto (X-q)(X-r)\) and \(T\bar H=A g^2 S\) give \(n_{i+1}=r n_i\) for \(i=0,1,2\). Thus \(V_1=n_0n_2-n_1^2=0\), without assuming \(n_0\ne0\). This is why the *actual* hole supplies an additional moment equation that case 1 did not have.

The \((g,s,y)\) degrees of \(C,F,V_1\) are \((0,3,4),(4,3,4),(12,2,2)\). Form the two exact inner resultants \(U=\operatorname{Res}_y(C,F)\), \(V=\operatorname{Res}_y(C,V_1)\) in the original coefficient algebra. Their true \((g,s)\) degrees are **\((16,20),(48,14)\)**; in particular the first true \(s\)-degree is 20, not its nominal bound of 24. Source calculation verifies this before reduction. Now \(\operatorname{Res}_s(U,K)\) and \(\operatorname{Res}_s(U,V)\) have \(g\)-degree at most
\[
 16\cdot3+20\cdot15=348,\qquad 16\cdot14+20\cdot48=1184.
\]
At \((193,167,88)\) both caps are attained; the leading coefficients are 83 and 36 and the gcd is one. This single projection covers either later physical hole position and possible simultaneous \(A=B=0\). No high-degree cofactor or individual diagonal is discarded.

## Characteristic-zero transfer and replay

The exact coefficient field is \(\mathbb Q(t,u)\); the quadratic and irreducible cubic fields are disjoint by their degrees. All denominators in the exact systems are units at the named simple places. In both branches fixed-size Sylvester determinants have the root implication **even at fiberwise leading losses**: evaluation at a finite common root gives a nonzero monomial kernel vector. The nominal sizes in reduction are fixed by the exact inner degrees, verified unchanged at all five listed specializations. In each branch the full final \(g\)-degrees and finite coprimality imply that the final characteristic-zero \(g\)-resultant is nonzero. This is a statement about the coefficient polynomials, not an assumed reduction of the physical tableau.

Run `python3 check_arithmetic.py` with `python-flint==0.9.0` from this directory. The script imports the neighboring [fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/fifth_graph.py); when working in separate directories pass `--graph PATH` to that folder. It checks the full exact parents, all polynomial scale divisions, and both finite pairs at \(p=193,1031\) for both literal signs and at \(p=1201\), with no coefficient cache. Compare the [output](exact-replay.txt). The separate `python3 independent.py` replay at \((1201,168,566)\) rebuilds the fifth reads directly from the three literal predecessor taps, samples all determinants at 1,190 nonzero diagonals and uses Newton interpolation at the proven degree caps. It imports no file from this or any neighboring packet. Both final arrays and both Bézout multipliers agree coefficient by coefficient with the exact-parent computation. See the [independent output](independent-replay.txt).

The [portable Lean receipt](../../lean/RKCert/ReviewedNative/SDIRK8ArithmeticTwoOrdinaryHolesFinite.lean) verifies the two complete Bézout identities at \((193,167,88)\) using `Init` and kernel evaluation. With radix \(2^{32}\) it checks the exact integer products of the packed coefficient lists, their lengths and leading coefficients, and upper bounds on all digits. Each left-side coefficient is at most \((d_f+d_q+2)192^2<2^{32}\), and each digit of the right side \(1+193Z\) is also checked below the radix; uniqueness of radix expansion therefore makes this a coefficientwise check, not evaluation at a residue point. The vectors are regenerated by `--vectors`. The [four release checks](portable-replay.txt) passed on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The physical and characteristic-zero extraction is source-level.

Combined with the [star case](../sdirk-eight-silent-eighth-two-holes/README.md), only a coprime or *one*-common-root profile remains in this mixed-quintic, quadratic-reverse, reverse-live silent-eighth chart. It does not exclude other supports or change the unrestricted real strict SDIRK8 interval **10–11**.
