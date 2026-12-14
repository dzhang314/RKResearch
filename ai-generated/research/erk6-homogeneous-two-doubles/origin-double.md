# An origin double cannot accompany a terminal singleton in scalar homogeneous ERK6

**Theorem.** Over an ordered field, a six-stage explicit tableau of scalar time-dependent homogeneous order at least six cannot have four distinct abscissae, two of them doubled, with one double at zero and the terminal stage a singleton. Combined with the separately proved case of two nonzero doubles, a two-double candidate must end at a repeated clock. This says nothing about a single double or the existence of a width-six tableau.

Use the notation and low-order identities (15)–(16) of the
[preceding two-nonzero-doubles proof](../ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md#two-nonzero-doubled-clocks-with-a-terminal-singleton): \(B_j=\mathbf b^\mathsf{T}\!A^j,\ T=A+C,\ r=B_1-B_0(I-C),\ \mathbf q=A\mathbf c-C^2\mathbf1/2\); in particular \(r\ne0,\ r\mathbf q=0\), and \(r\) annihilates every clock vector on these four nodes. The tall condition makes \(b_6\) and every adjacent tap nonzero. Thus the first and last clocks are \(0,1\): the last singleton has \(r_6=0\) and \(r_6=-b_6(1-c_6)\). Write \(x\) for the nonzero double, \(y\) for the other singleton, and \(\ell\) for the second origin. The two quartic-node quadrature moments give \(x+y=1,\ xy=1/5\); the total weights on \(0,x,y,1\) are \(1/12,5/12,5/12,1/12\). In particular \(x\notin\mathbb Q,\ x,y>0\) and \(c_2\ne0\).

## One invariant for all orders of these clocks

For clocks \(a,d\), let \(W_{ad}\) sum \(b_i a_{ij}\) over pairs \(j<i\) with unordered clocks \(a,d\); let \(S_{ad}=W_{ad}\) for \(a\ne d\) and \(S_{aa}=2W_{aa}\). Let \(m_a\) be the total weight at \(a\), \(N(t)=t(t-1)(t-x)(t-y)\), and \(v_j=(a^j)_a\). The quadratic-in-rate part of the scalar RK output is \(\tfrac12(F(c))^\mathsf TS F(c)\) on the four clocks. Scalar homogeneous order six gives \(v_i^\mathsf T(S-\mathbf m\mathbf m^\mathsf T)v_j=0\) for \(i+j\le4\) by comparing quadratic terms in the rate jet to \(\tfrac12(\int F)^2\).

Among \(0\le i,j\le3\), the only unprescribed entries are \((2,3),(3,2),(3,3)\). In this Vandermonde basis, the two free symmetric matrices have the form \(\boldsymbol\omega\boldsymbol\omega^\mathsf T\) and \((C\boldsymbol\omega)\boldsymbol\omega^\mathsf T+\boldsymbol\omega(C\boldsymbol\omega)^\mathsf T\), where \(\omega_a=1/N'(a)\) and \(C\) here is diagonal multiplication on the four clocks. Indeed \(\sum_a a^j\omega_a=0\) for \(j\le2\), and it is 1 at \(j=3\), by leading coefficients in Lagrange interpolation. Thus the correction at \(a,d\) is \((L(a)+L(d))/(2N'(a)N'(d))\) for an affine \(L\). The singleton diagonals \(S_{yy}=S_{11}=0\) specify \(L(y)=-1/720,\ L(1)=-1/3600\). Consequently, writing \(\mu=5/12\),
\[
 W_{00}=\frac{5(x-1)}{72},\quad W_{xx}=\frac{25x-15}{72},\quad
 W_{xy}=\frac{40-25x}{72},\quad W_{0x}=\frac{5}{12}-\frac{5x}{8}. \tag{A}
\]
In particular \(W_{00}=b_\ell a_{\ell1}\ne0\), so \(b_\ell\ne0\).

The row \(rT\) is supported before stage 6, hence sees only \(0,x,y\). There \(t^3=t^2-t/5\), giving \(\beta=-\epsilon\) by the checked moment identities. On nonzero clocks \(t^3=2t^2-6t/5+1/5\); the moments of \(\mathbf q\), including \(q_1=0\), give \(b_\ell q_\ell=-5\epsilon\). In fact \(\epsilon\ne0\). Otherwise \(\mathbf q\) is not a cubic clock vector: a cubic representative would be divisible by \(t\), and the three zero moments against \(1,t,t^2\) give the nonsingular shifted Gram matrix of determinant \(1/43200\), contrary to \(q_2=-c_2^2/2\). But \(q_\ell=q_1=0\); if \(r\) has a nonzero \(x\)-fiber part, \(r\mathbf q=0\) makes \(\mathbf q\) constant there too, making it a cubic clock vector. In the other case \(r\) is supported only on the origin and \(\ker r=\operatorname{span}(\mathbf1,\mathbf c,C^2\mathbf1,C^3\mathbf1,\mathbf q)\). The moment identities for \(rT\) make this space \(T\)-invariant, and the support makes it \(C\)-invariant. Therefore \(A\) preserves this five-dimensional space, forcing \(A^5\mathbf1=0\), contrary to the tall moment.

## The same factorization at zero and at the nonzero double

For the rational-rate numerator with rate \(\tau/(1-\theta t)\), at \(\theta=1/x,\ \tau=\theta u\), every surviving path visits both copies of \(x\). At infinity, taking the coefficient of \(\theta^6\) after \(\tau=\theta u\), each surviving path visits both origins. The paths factor at the two copies. The tail after the later copy uses denominators \(x-c_j\) at the finite pole and \(-c_j\) at infinity. The incoming and transfer factors together give \(u(u+1)\), besides the start factor \(u\). At the nonzero pole this follows from the incoming root \(u=-1\) and the nonempty transfer. At infinity the transfer from stage 1 itself has \(u(u+1)\): its coefficient is the highest \(\theta\)-degree of the stage numerator at the second origin, and at \(u=-1\) the actual stage value is \(1-\theta c_\ell=1\) (row sums), so that degree drops. All highest-degree path terms use the full adjacent chain and are nonzero.

The remaining cubic polynomials, up to the harmless constant 720, are
\[
 Q_0/u:\ (u-1)(u^2+(3-6x)u+2),\qquad
 Q_x/u:\ (u-1)(u+1)(u+2). \tag{B}
\]
For direct substitution use \(720 Q_e=720\sum_{j=2}^6 [z^{6-j}]E_e(z)\prod_{h=2}^{j-1}(u+h)/j!\), with \(E_x=(1-xz)(1-yz)(1-z)\) and \(E_0=(1-xz)^2(1-yz)(1-z)\). The zero-pole quadratic has discriminant \(-31/5\).

If \(c_5=y\), \(rT\) sees only \(0,x\); its moments against \(1,t\) vanish, so \(rT C^2\mathbf1=2\epsilon=0\), impossible.

If \(c_5=0\), its linear tail \(b_5-(B_1)_5u\) has root 1 by (B), hence \(r_5=0\) and \(r\) is supported only on the \(x\)-fiber. Because \(rA\) kills \(1,c\) but gives \(2\epsilon\) on \(c^2\), at least three distinct earlier clocks must precede the last \(x\); it must be stage 4. Put \(a=c_2,d=c_3\), so \(\{a,d\}=\{x,y\}\). The values of \(\mathbf q\) at the first three clocks have squared-term interpolant coefficient \(-3/2\), since \(rA\mathbf q=-3\epsilon\) and \(rA C^2\mathbf1=2\epsilon\); the coefficient for \(A\mathbf c\) is \(-1\). Its first two entries vanish, so \(d_3=(A\mathbf c)_3=-d(d-a)\). The nonzero-double tail at stage 4 has value \(r_4/(x-1)\ne0\) at \(u=1\), using \((B_1)_5=b_5\) and \(c_6=1\). Therefore it is \(b_4(u+1)(u+2)/2\). Its leading coefficient gives \(b_5a_{54}=-b_4/10\); the tall moment gives \(J=b_4a_{43}=-1/(72d_3)\). As \(r\mathbf q=0\), the two \(x\)-entries of \(A\mathbf c\) agree. Consequently the actual \(W_{xy}\) is \(\mu d_3/a+J\) when \(a=x\), and \(\mu d_3/a-(x/y)J\) when \(a=y\). Subtracting (A) gives respectively \(-5y/4\) and \(-5x/4\), a contradiction.

## The penultimate nonzero double

If \(c_5=x\), the tail \(b_5+(B_1)_5u/(x-1)\) has a root \(\lambda\in\{1,-1,-2\}\) by (B), and \(z=b_5\ne0\). Put \(k=y/\lambda\), so \((B_1)_5=kz\). The root 1 would leave \(r\) supported only at the origin; \(r\ne0\) and \(r\mathbf q=0\) then imply \(q_\ell=0\), contrary to \(b_\ell q_\ell=-5\epsilon\). Thus \(\lambda=-1\) or \(-2\). There are two placements of the second origin, \(\ell=3,4\), since \(c_2\ne0\).

The following single test handles both placements. Leaving one stage out of the unique six-stage path gives
\[
 720\,\mathbf b^\mathsf{T}\! A^4\mathbf1
 =\frac1{a_{21}}+\sum_{i=2}^5\frac{a_{i+1,i-1}}{a_{i+1,i}a_{i,i-1}}
   +\frac{b_5}{b_6a_{65}}. \tag{C}
\]
This sum must be 6. All its denominators are nonzero by the six-stage tall moment. Write \(E\) for this sum minus 6.

**Second origin at stage 4.** The chronological clocks are \((0,a,d,0,x,1)\), where \(\{a,d\}=\{x,y\}\). Put \(w=b_4,\ g=a_{32}\). The transfer at infinity, after removing \(u(u+1)\), must have root 1 by (B), and comparing its highest and lowest coefficients gives \(a_{43}=-d\,a_{41}/g,\ a_{41}=W_{00}/w,\ a_{42}=-a_{41}-a_{43}\). The zero-clock tail is \(w(u^2+(3-6x)u+2)/2\); its leading and linear coefficients give \(b_5a_{54}=xw/(2k)\) and \((B_1)_4=w(6x-3-\lambda)/2\). By (A), \(F=b_5a_{53}\) is \(W_{xy}-\mu g\) if \(a=x\), and \(W_{xx}\) if \(a=y\). Summing the \(0,x\) pairs from those rows gives \(W_{0x}=\mu x+M-W_{xx}-W_{xy}\), where \(M=-W_{00}+d W_{00}/g+\mu g\) if \(a=x\), and \(M=-d W_{00}/g\) if \(a=y\). The skipped-stage identity (C) becomes
\[
 E=\frac{d-a}{ga}+\frac1d-\frac{2kgF}{xdW_{00}}+\frac{6x-3-\lambda}{x}-6.
\]
Let \(P=72g(\mu x+M-W_{xx}-W_{xy}-W_{0x})\). The resultant in \(g\) of \(P,gE\), after \(x^2=x-1/5\), gives the four entries below. Every entry is nonzero since \(x\notin\mathbb Q\); \(P=E=0\) is impossible.

| \(a\) | \(\lambda=-1\) | \(\lambda=-2\) |
|---|---:|---:|
| \(x\) | \(900(640x-421)\) | \(450(295x-168)\) |
| \(y\) | \(45(40x-29)\) | \(15(105x-76)\) |

**Second origin at stage 3.** The clocks are \((0,a,0,d,x,1)\), where \(\{a,d\}=\{x,y\}\). Put \(w=b_3,\ g=a_{43}\). The fourth-clock branch \(d=x\) is detected by (A) alone: all \(0,x\) pairs sum to \(\mu x-W_{xy}-W_{xx}\) by the stage-4 and stage-5 row sums, whose difference from (A) is \(5(15x-11)/72\ne0\). Hence \(a=x,\ d=y\). Write \(t=g/w,\ H=b_5a_{54}\), and \(V=b_5a_{53}/x\). At infinity the zero-clock tail is \(-w(u-1)(u^2+(3-6x)u+2)/2\). Matching its cubic and quadratic coefficients gives \(H=xy/(2kt)\) and \(kV=w(3x-1-\lambda/2)-(B_1)_4g/y\). Now \(B_{1,4}=\mu x\) because the stage-4 clock \(y\) is a singleton, and \(a_{42}=(W_{xy}-H)/\mu\). The \(0,x\) pairs sum to \(\mu x-W_{00}-W_{xx}-H\), so (A) gives \(H=(45x-10)/72\) and \(t=36\lambda x/(45x-10)\). The first two skipped-stage terms in (C) cancel since \(a_{32}=-a_{31}=-W_{00}/w\), and the others reduce to
\[
 E=-\frac{a_{42}}{tW_{00}}+\frac{6x-2-\lambda}{y}
       +\frac{2\mu t(y-x)}{y^2}-6 .
\]
Substitution yields \(E= (1895x-952)/33\) for \(\lambda=-1\), and \(E=13(190x-83)/33\) for \(\lambda=-2\). These are nonzero, completing the proof.

The arithmetic can be checked in \(\mathbb Q[x]/(x^2-x+1/5)\): reduce each displayed rational expression before taking the resultant, then reduce the resultant again. Independent computations used reconstruction and direct \(\mathbf b^\mathsf T A^4\mathbf1\), and the skipped-stage identity (C); both produce the displayed certificate. Only the ordered-field statement is asserted, not a positive-characteristic exclusion.
