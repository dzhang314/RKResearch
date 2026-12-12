# An active quadratic marker with paired sixth/seventh clocks cannot also pair eighth/ninth

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), assume literal1 is \(h\)-active, \(M_3\) is genuinely quadratic, and physical sixth and seventh have the same abscissa. Then eighth and ninth abscissae are distinct. This includes a canceled base pole at the alleged common abscissa. Together with the [distinct inlet exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-distinct-inlet-complete/README.md), this forces paired sixth/seventh and distinct eighth/ninth within this active quadratic shape, but does not exclude that last alternative or the silent literal origin. The unrestricted real ERK12 interval remains **19–20**. Written characteristic-zero proof with exact arithmetic replay, not native Lean.

## 1. The original paired frame, including a canceled pole

Use the [original first-six arithmetic and paired frame](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-linear-intercept-paired-exit/README.md#1-reduce-a-repeated-early-pair-to-a-single-coefficient-field), with \(t=c_3\ne0,\ A=D_5(2t)\ne0,\ B=D_5(t)\). The true first-five reads determine the normalized \(P=-4XD_5(tX)/(3A)\) and
\[
  m=\frac23+\frac{2A+4B}{3A}(X-2)+\alpha(X-1)(X-2).
\]
The paired sixth/seventh abscissa \(S\notin\{0,1,2\}\), with sixth head \((S,f(S),w_h(S))\) as before, has virtual \(W\)-read \(-S^3(3S^2-15S+20)/12\) and \(W\)-slope \((14-3S^2-3S)/12\). The two actual heads make the marker constant along that line, giving
\[
 \alpha=\frac{3AS^2+9AS-4A-16B}{12A(S-1)},\qquad
 \mathcal L(S,t)=\frac{16D_5(tS)-AS^3(3S^2-15S+20)}{S-2}=0 .
\]
The \(S-2\) division of the numerator is exact and the label is forbidden. Let \(J=(X-1)(X-2)(X-S)\), \(K=(X-2)(X-S)\), and \(T_2=3S^2-15S+20>0\) over the reals. The [original five-column paid inverse](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-fixed-complete/README.md#2-three-grade-six-rows-and-the-original-square) yields the old driver \(W_0\) and
\[
 m+XW_{0,V}=KD,\quad D=X-\rho,\quad \rho=\frac{3+S}{4}-\alpha
                         =\frac{-3S-5+16B/A}{12(S-1)}.
\]
The true eighth base marker is \(D V_8=N\) off the filled pairs, where \(N=(P-XW_0(X,0))/K\) is a polynomial divisible by \(X\). No division by \(D\) is needed for this identity. The old driver rebate of a donor at \(x\) is the particularly simple \(\Delta=-5xJ(x)\), independent of its head, by interpolation of the corrected input \((X-1)V\).

Suppose \(x=X_8=X_9\). By the [physical rank budget](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md), \(x=1,2,S\) would give a third active peer, while \(x=0\) would give the true \(V=0,W_0=0\) at eighth and duplicate the active literal origin. Thus \(xJ(x)\ne0\). The two true heads differ and both are nonzero by \(Bv=hP_1(c)\) with \(P_1\) a nonzero multiple of \(X\). Write \(C_i=A_i+VB_i\) for the three grade-six base residuals with free term \(VJ\ell_i\), and \(E_i(x,V;x)\) for the paired frame's corrected common-clock donor coefficient. At either head the marker difference is
\[
 K(x)D(x)(V_9-V_8)+x\tau\Delta(x)=0 .
\]
If \(D(x)=0\), the original adjacent tap \(\tau\) is zero. The calibrated residuals at the two distinct heads would then force \(A_0(x)=A_1(x)=0\). But \(A_i=X^2 K a_i(X)\), and the exact resultant of \(a_0,a_1\) equals \(-S(S-2)^2/(144T_2)\ne0\). The replay reconstructs these rational polynomials from the actual paired inputs, with no fixed-marker assumption. Hence a canceled pole is impossible. Now \(D(x)\ne0,\ \tau\ne0\) and
\[
                    V_9-V_8=5x^2(x-1)\tau/D(x).
\]

## 2. Two degree-small equations and finite scale projection

In each grade-six equation subtract the original eighth calibration from the ninth. The coefficient of the head difference is \(-A_i(x)/V_8\). With the marker difference and \(D V_8=N\) this gives \(N E_i=5x^2(x-1)A_i\). The original inverse gives
\[
 E_0=-Sx(x-1)K R_d/T_2,\qquad
 E_1=K(e_1+V),\qquad R_d=-3S^2+2Sx+11S-5x-10 .
\]
These identities include the true old-driver correction; \(e_1\) is the head-free part of \(E_1/K\). In particular the first donor coefficient is independent of the head and the second has head coefficient exactly \(K\). The two equations become
\[
       -S R_d(N/X)/T_2=5x^2 a_0,\qquad
       N D e_1+N^2-5x^4(x-1)D a_1=0 .
\]
Define \(\widehat a_0=12T_2 a_0,\ \widehat a_1=4T_2 a_1,\ \widehat e_1=T_2 e_1/X,\ N_*=12A(N/X),\ D_*=12A(S-1)D\). The replay constructs \(N_*\) by ordinary division in \(X\) of \(-16D_5(tX)-12A W_0(X,0)\) by \(K\); its only remainder is \(-(X-2)\mathcal L\), so the quotient is the true polynomial whenever \(\mathcal L=0\). The cleared equations are
\[
 \begin{aligned}
   F_0&=-S R_d N_*-5 A x^2\widehat a_0=0,\\
   F_1&=N_*D_*\widehat e_1+(S-1)T_2 N_*^2-15A x^2(x-1)D_*\widehat a_1=0.
 \end{aligned}
\]
Modulo \(\mathcal L\), the factor \(x-1\) of \(F_1\) is exact; the replay checks its polynomial division remainder is a multiple of \(\mathcal L\). The physical \(x\ne1\), so use its quotient. The two head-equation degrees in \(x\) are at most 4 and 5. Their exact resultant in \(x\) has only the explicitly removed \(T_2^4\) guard and leaves a polynomial \(\mathcal C(S,t)\) of bidegree \((34,65)\).

Take the exact resultant of \(\mathcal C,\mathcal L\) in \(S\). This degree-370 projection has the factorization up to a nonzero constant
\[
     t^4 A^{12}(A-2B)^4(A-704t^5)^{20}G_{186}(t).
\]
The first two factors are physically nonzero. Both small quintics are irreducible; for \(A-2B=0\) the physical \(\mathcal L\) has a true factor \(S-1\), and its cubic quotient has full leader and constant gcd with \(\mathcal C\) at the simple place \(17,\ t=1\). This excludes the small field rather than merely encountering a forbidden residue \(S=1\). For \(A-704t^5=0\), the \(S^4\)-coefficient of the true \(\mathcal L\) vanishes identically; the exact degree-three polynomial has full unit leader and constant gcd with \(\mathcal C\) at \(23,\ t=5\). In each field the checked cubic first makes every actual \(S\) integral before the gcd test. These are the true degree drops. No elimination step assumes a nonzero specialization of an unknown head-equation leading coefficient.

The remaining primitive polynomial \(G_{186}\) is irreducible by full-degree reduction at 1777. Its simple place at \(37,\ t=12\) has the full \(\mathcal L\) leader, and the reduced \(S\)-gcd is \(S-12\). At this \(S=12\) residue the head equations retain degrees 4 and 5, and their gcd is \(X-24\). This gives, in order, integrality of the actual \(S\) and actual common late clock at extending places and uniqueness of their respective residues. In particular \(S\notin\{0,1,2\}\), \(x=24\) is a regular distinct label there, and \(D(x)\), the actual head and its calibration denominators remain units.

## 3. The true tenth-stage system and the residual quadratic

The active-origin paired true square is \(V^2=V\mathcal R+qW,\ \mathcal R=R_0+k_5R_1,\ q=-3k_5X/2\), with cubic interpolants \(R_0,R_1\) fixed by \(0,1,2,S\) in the [old frame](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-linear-intercept-paired-exit/README.md#3-different-later-clocks). The eighth square recovers the actual fifth head parameter
\[
       k_5=\frac{V_8^2-V_8R_0(x)}{V_8R_1(x)-3xW_0(x,V_8)/2}.
\]
This denominator is a unit at the checked place. The ninth is the other distinct root of the original common-clock square after substituting \(W=(P-mV)/x\), so \(V_9=\mathcal R(x)-q(x)m(x)/x-V_8\). The replay checks these actual reconstructions, true square and original ninth equations; its actual \(W\) surplus above the old base driver is \(I=W_9-W_0(x,V_9)\), and the earlier tap is \(I/\Delta(x)\).

For the physical tenth, the four equations on \((V,\tau_8,\tau_9,1)^{\mathsf T}\) are the three paired calibrated rows and the true marker. In row \(i\) the head and constant columns are \(B_i-\ell_i J,\ A_i\). Its two donor columns are \(E_i(x,V_8;X)\) and \(E_i(x,V_9;X)+I\,\mathbf 1_{\{i=2\}}\); only the \(W\) input acquires the actual ninth surplus. The marker row is \([KD,\ X\Delta(x),\ X\Delta(x),-KN]\). The degree caps are \(3,1,1,6\) by column, and subtracting one donor column from the other makes the latter constant because the driver rebate is head-independent. Thus the determinant degree is at most ten. At \(0,1\) the true old heads with zero taps solve the four equations. The true old paired affine lines at 2 and \(S\) give exact double factors because both the head and constant columns vanish there. At \(x\) the padded earlier eighth and ninth rows give two independent null vectors, so the determinant and its derivative vanish there. This gives the exact factor \(X(X-1)(X-2)^2(X-S)^2(X-x)^2\), leaving degree at most two. It retains full degree and reduces up to a unit to \(X^2+25X+17\), irreducible at 37.

Physical tenth cannot use either of the three filled pair labels \(2,S,x\). At \(0,1\) a checked rank-three minor forces the known zero-tap solution, violating actual local rank by reproducing the earlier features. Otherwise the unit-led residual quadratic makes its true clock integral. At both residual roots in the quadratic residue field a rank-three minor is a unit, so the actual unknown head and taps are integral and reduce to the unique linear solution. Both reduced solutions fail the original tenth square with its actual driver surplus. Thus the common eighth/ninth alternative is impossible, as claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
