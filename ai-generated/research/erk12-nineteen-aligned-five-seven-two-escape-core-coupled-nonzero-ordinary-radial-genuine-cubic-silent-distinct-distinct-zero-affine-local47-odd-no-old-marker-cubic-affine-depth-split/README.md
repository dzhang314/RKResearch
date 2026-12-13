# The no-old marker quartic splits by the actual midpoint depth

**Proposition.** Retain the odd affine off-filled, no-old-marker hypotheses of the [marker pencil](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-clock-determinant-and-midpoint-depth/README.md), and let \(\Delta(t,r)\) be that exact cleared quartic determinant in residue. It factors as a specified cubic in \(r\) and a polynomial affine in \(r\). At a rank-three point in the zero-scaled-square \(q\)-pole leaf, the cubic is exactly the shallow-midpoint case \(p<h_g\); at equal depth \(p=h_g\) the cubic is nonzero and the affine equation uniquely determines \(r\) at the given \(t\). The shallow cubic and the equal-depth affine law are residue conditions, not classifications of lifts or finite sets of scales. No unrestricted improvement (**19–20** over the reals). Source-only proof; no new arithmetic selector.

## 1. The fifth clock read is exactly one cubic, not two independent equations

All computations here are in characteristic \(47\). In the notation of the [source pencil](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-rank-and-filled-filters/README.md#1-a-constant-marker-quotient-leaves-at-most-three-residue-pairs), retain \(h_0=3-40t,\ L=1+h_0+2C=-40tQ_t,\ V_0=-8C-3h_0+4M-2=20t^2Q_t'\), and \(b_0=(V_0-L)/L\). The actual \(t,L,r,2-r,j_c\) are units. Let
\[
 s=\frac{b_0(2-r)}{2r},\qquad v=\frac{r}{2-r},\qquad W_t=V_0-L.
\]
Work first with the unscaled normalized-\(X\) numerator and denominator \(A_p,B_p\) of that source. A null vector of the five-row pencil is exactly the pair of affine \(L_D,L_Z\) for which \(A_p L_D-B_p L_Z\) is a scalar times \(D_5(tX)\): the four old marker roots and the added fixed midpoint are distinct, and the polynomial to be tested has degree at most five. A zero scalar is impossible for a nonzero pair, because \(X^2\mid B_p,\ A_p(0)=2j_c\ne0\) would require \(X^2\mid L_D\), making \(L_D=L_Z=0\). Since \(D_5(0)=-1\), the constant term of \(L_D\) is nonzero. Normalize it to \(1\); then the equation must be
\[
                  A_p(1+sX)+2j_cD_5(tX)=B_p L_Z .                 \tag{1}
\]
Indeed, write \(A_p=(X-2)(-j_c+C_1 X+C_2X^2+C_3X^3)\). The old formulas give
\[
 \frac{e_c}{j_c}=-\frac1r-\frac{h_0}{2},\qquad
 \frac{\beta_c}{j_c}=\frac{1/r+s}{2},\qquad
 \frac{C_1}{j_c}=1-\frac{h_0}{2}+s .
\]
The first two follow from \(2U+V_0=L\) and the paid original coefficient clearings. Comparing the \(X\)-coefficient of (1) fixes the slope to the displayed \(s=b_0(2-r)/(2r)\), because \([X]A_p=-j_c-2C_1\) and \(D_5'(0)=20\). Thus the constant and linear coefficients of the left side of (1) already vanish.

The remaining exact divisor of \(B_p\), up to its unit scalar, is \(J=X^2-5X-9\), coprime to \(X^2\). To derive its two reads, the original \(\zeta_c\) equation and \(K=(2+h_0r+Cr^2)/(r^2(2-r))\) give \(C_3/j_c=(-h_0+2s+3Lv)/8\). The fixed identity \(C_1+3C_2+8C_3=j_c/4\) then gives
\[
 A_p/j_c\equiv a_0+a_1X\pmod J,\qquad
 a_0=9+15t+36s+7Lv,\qquad a_1=-10-14t+4s+37Lv .
\]
For example, the coefficients of \(C_3/j_c\) and of \(s\) in this remainder before substituting \(C_3/j_c\) are \(36X+3\) and \(-5X\), respectively; the baseline is \((5h_0/2-4)X+17/4\). Also \(X^2=5X+9,\ X^3=34X+45,\ X^4=27X+24,\ X^5=18X+8\bmod J\), so the two coefficients of \(D_5(tX)\bmod J\) are
\[
 E_0=22t^5+23t^4+11t^3+t^2-1,\qquad E_1=26t^5+20t^4+t^3+11t^2+20t .
\]
In the remainder of \((1+sX)(a_0+a_1X)+2D_5(tX)\), use \(sLv=W_t/2\) exactly. The constant term is
\[
                 F_0=7Lv+36s^2+(15t-7)s+C_t,\qquad
                 C_t=9+15t+2E_0+2W_t=5t^5+8t^4+11t^3+36t^2+t+7.
\]
The linear term is \(37Lv+9s^2+(10-8t)s-10-14t+2E_1+2W_t=12F_0\) identically. In particular the apparent second read is not independent. The constant identity here follows directly from \(W_t=4t^5+28t^4+18t^3+17t^2+40t\) in characteristic \(47\).

It follows from monic division by \(J\) and the already paid \(X^2\) that the five-row pencil has a null vector **if and only if**
\[
 \begin{split}
 G_3(t,r)&=r^2(2-r)F_0\\
     &=7Lr^3+9b_0^2(2-r)^3+\frac{(15t-7)b_0}{2}\,r(2-r)^2+C_t r^2(2-r)=0 .
 \end{split}                                                     \tag{2}
\]
When it vanishes, (1) defines an affine \(L_Z\) by actual polynomial division. No unit value of \(B_p\) at the midpoint is needed. \(G_3\) is truly cubic as a polynomial over \(\mathbb F_{47}(t)\): at the formal \(t=1\), \(L=18,\ b_0=19,\ C_t=21\), and its cubic coefficient is \(34\ne0\). A particular allowed evaluation of \(t\) may lose degree. If \(b_0=0\), after the paid exclusion of \(r=0\) equation (2) is simply \((7L-C_t)r+2C_t=0\), with coefficients not both zero.

## 2. Exact factorization of the four-row determinant

Use physical \(Z=tX\) and exactly the original cleared columns \([\widetilde{\mathcal A}_p,Z\widetilde{\mathcal A}_p,-\mathcal B_p,-Z\mathcal B_p]\bmod g_Z\) for \(\Delta\). Work temporarily over \(K=\mathbb F_{47}(t)\). In \(K[r]/(G_3)\), both \(r\) and \(2-r\) are units: \(G_3(t,0)=72b_0^2\), \(G_3(t,2)=56L\), and \(L,b_0\) are nonzero rational functions. The proof of (1) and (2) works in this quotient without any squarefree assumption or any further inverse. The original physical numerator and denominator are \(t^4 A_p(Z/t)\) and \(t^4 B_p(Z/t)\); the numerator was additionally cleared by \(F_{\rm den}\). Thus \(L_D(Z/t),F_{\rm den}L_Z(Z/t)\) from (1) are in the four-row kernel, with a component exactly \(1\). Multiplying by the adjugate now shows \(\Delta=0\) in the quotient. This proves \(G_3\mid\Delta\), including any multiplicities; no inference from just geometric roots is used. Since \(\Delta\) has \(r\)-degree at most four, the quotient is affine in \(r\).

For an explicit quotient, let \(D_0(t),D_2(t)\) be the determinants with the **same physical denominator columns and basis** but numerator columns respectively \(Z(Z-2t)^3\) and \(Z^2(Z-2t)(8t-3Z)\), with their \(Z\) multiples. Formally at \(r=0\) the cleared coefficients \(F_{\rm den}(K,e_c,j_c,\zeta_c,\beta_c)\) are \(2L,4L,0,L+V_0,-2V_0\). Hence the first numerator becomes \((L-V_0)Z(Z-2t)^3\). Formally at \(r=2\) it is the already checked \(L^2Z^2(Z-2t)(8t-3Z)\). These specialize the cleared polynomials only. Consequently
\[
 \Delta(t,r)=G_3(t,r)\left[(1-r/2)\frac{L^2D_0(t)}{72}
                                  +(r/2)\frac{L^3D_2(t)}{56}\right].       \tag{3}
\]
This identity evaluates at every actual paid \(t\), including \(b_0=0\): the \(b_0^2\) at the formal \(r=0\) canceled exactly, and the right side has no denominator other than numerical units and powers of the already paid \(L\). No division by the leading coefficient of \(G_3\) is used in this specialization. The old proof of coprimality at formal \(r=2\) shows \(D_2(t)\ne0\) for every \(t\ne0\). Hence the bracket at \(r=2\) is nonzero at every paid \(t\). If the bracket has any root, its affine slope must be nonzero, and there is exactly one such \(r\), rational in \(t\); no inference from a lowered cubic degree is involved.

## 3. Keep the two original depths and low rank distinct

In the \(q\)-pole zero-scaled-square equality leaf, the true midpoint depth proof gives \(p\le h_g\) and \(\bar H=g_Xh_1\ne0\). It also gives \(\bar H(\mu)=0\) exactly when \(p<h_g\), at the fixed \(\mu=1/(2t)\). By the original \(H=G_c L_D-N_{\rm old}L_Z\) and \((X-2)N_{\rm old}=12P+X^3(3X^2-15X+20)\), this reduced read is exactly the fifth pencil read (multiply by the unit \(\mu-2\); evaluation at \(P(\mu)=0\) and unit \(\mu\) pays the equivalence). In rank three the four-row kernel is a single line. Thus if \(G_3=0\), the five-row candidate line from (1) must be this actual line and \(\bar H(\mu)=0\). Conversely actual \(\bar H(\mu)=0\) always gives (2). Therefore \(p<h_g\) is precisely the cubic factor condition for rank three. At \(p=h_g\) the cubic is nonzero, and (3) forces the affine \(r\) law. If both factors vanish in rank three, it belongs to the shallow case, not both true depths. Rank two uses a larger kernel and is governed by its separate fixed cubic in \(t\); the depth equivalence is not transferred to it.

No exclusion follows just by rechecking both shallow coefficient rows, since they are proportional identically. Further original relations are needed for any claim of finite scale support or exclusion.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
