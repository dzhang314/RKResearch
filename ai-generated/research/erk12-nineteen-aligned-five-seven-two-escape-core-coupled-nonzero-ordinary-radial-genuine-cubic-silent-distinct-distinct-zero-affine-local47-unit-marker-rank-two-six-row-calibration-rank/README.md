# The six-row recovery rank from the original safe secant

**Proposition.** Keep the original first-six-singleton integral ingress of the [common-scale recovery](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-six-singleton-quartic-recovery/README.md), and in addition pay integral \(m,\zeta,\gamma,Q,\mathcal T\), unit \(Q(0)Q(1)Q(2)\), and unit safe secant \(Z_{\mathrm{sec}}\) in the integral monic \(\mathcal T\) quotient. The first five recovery rows have residue rank either three or four, with the exact tests below. In particular, when \(\bar\pi=0\) they already have rank four, without a pole inverse. When \(\bar\pi\ne0\) a nonzero reduced compensated late residue class pays rank four. If this class vanishes, the genuine tenth row is the only remaining rank test on these hypotheses. This does not recover an unearned tenth head or supply the other ordinary-square guards. Source only.

Use the genuine [old coefficient formulas](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md)
\[
 \begin{gathered}
 Q=X^2-eX+j,\quad Q_2=Q(2),\quad \xi=(e-2)/j,\quad
 \mathcal T=X^2-(2+\xi\pi)X+\pi,\\
 Z_{\mathrm{sec}}=\zeta(X-2)+\gamma/4,\qquad
 \gamma=20-8e+3j .
 \end{gathered}
\]
The actual earlier late heads satisfy \(D_{\mathrm{old}}V_{\mathcal T}=N_{\mathrm{old}}\), even at a zero of the old affine denominator. Use this as an identity, not a head recovery by division. From the defining polynomial relation
\[
 (X-2)N_{\mathrm{old}}=12P+X^3(3X^2-15X+20)
\]
and \(D_{\mathrm{old}}(X-2)-12m=14-3X^2-3X\), one gets the original driver identity
\[
  W_{\mathcal T}=W(X,V_{\mathcal T})\bmod\mathcal T,\qquad
  W(X,V)=\big[-X^3(3X^2-15X+20)+(14-3X^2-3X)V\big]/12.
\]
The second polynomial relation is direct substitution of the pinned \(D_{\mathrm{old}},m\) formulas. This avoids division by either \(X-2\) or \(D_{\mathrm{old}}\) at a true or reduced clock. The [safe secant formula](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md#1-work-over-the-curve-without-choosing-an-order-for-either-old-pair) is \(V_{\mathcal T}=f+X(X-1)Q/Z_{\mathrm{sec}}\) in the same quotient, with \(f=X^2(2-X)\). Its exact head is distinct from a value obtained by substituting into a reduced zero denominator.

## 1. The only possible dependence after the harmonic rows

Rank of the original six-row system is the rank of its first column followed by three columns \(V,XV,X^2V\), with signs immaterial. Its first column \(D(tX)\) is a unit scalar multiple of \(P\). Subtract its integral \(mV\) combination to give first column \(W=P-mV\). This is a basis change of unit determinant up to a unit scalar; use it everywhere in the literal row, the two remainder pairs and the tenth row.

At the literal label \(X=1\) one has \(V=1,W=0\). On \(Q\), the genuine \(V=f\) and \(W=w_h=X^2(X-1)(3X-7)/3\). The three \(V,XV,X^2V\) columns are independent already on these three rows: \(f\) is a unit modulo \(\bar Q\) and \(1\) is disjoint from \(\bar Q\) by the named harmonic guards. A polynomial of degree at most two in their kernel is divisible by the degree-three monic product \((X-1)\bar Q\) and is zero. This argument uses remainder coefficients, not distinct reduced harmonic roots.

The only possible expression \(W=Vw\) with \(\deg w\le2\) fitting those rows is
\[
             w=(X-1)\lambda(X),\qquad
             \lambda(X)=\frac{-X+e-2-3Q_2}{3Q_2}.
\]
Indeed \((2-X)\lambda=(3X-7+Q/Q_2)/3\) as a polynomial and \(w(1)=0\). Consequently \(fw=w_h\) modulo \(Q\), also after reducing. Uniqueness follows from the three-column independence. This \(w\) is integral. Therefore the first five rows have rank four exactly when \(\bar W_{\mathcal T}-\bar V_{\mathcal T}\bar w\ne0\) in the monic \(\bar{\mathcal T}\) quotient.

## 2. Exact residue class before any \(\pi\) division

Write \(S_0=(14-3X^2-3X)/12\). Use \(W(X,f)=w_h\) as a polynomial, the preceding identity for \(\lambda\), and the true second secant:
\[
 \begin{aligned}
 W_{\mathcal T}-V_{\mathcal T}w
   &\equiv -\frac{X^2(X-1)Q}{3Q_2}
       +(S_0-w)\frac{X(X-1)Q}{Z_{\mathrm{sec}}}\\
   &\equiv \frac{X(X-1)Q}{12Q_2 Z_{\mathrm{sec}}}\,K'(X)
                \pmod{\mathcal T},\\
 K'(X)&=Q_2(14-3X^2-3X)-4(X-1)(-X+e-2-3Q_2)-4X Z_{\mathrm{sec}}.
 \end{aligned}
\]
All coefficients in this last formula and the allowed inverse are integral before any \(\pi\) division. Directly \(K'(0)=2j,\ K'(2)=2Q_2,\ [X^2]K'=-3Q_2+4-4\zeta\). Also \(\mathcal T(0)=\pi,\ \mathcal T(2)=\pi Q_2/j\) exactly.

* If \(\bar\pi=0\), \(\bar{\mathcal T}=X(X-2)\) since \(\xi\) is integral. At the **residue** \(X=2\), the last displayed prefactor is a unit by \(Q_2\) and the secant unit. The value \(K'(2)=2Q_2\) is also a unit. Hence the class is nonzero and rank is four. No exact old label was identified with the filled \(2\).
* If \(\bar\pi\ne0\), define the true integral original calibration denominator
\[
        \delta_+=2\zeta+j/\pi-3e+3j/2+4 .
\]
It is the denominator of the pinned \(\ell_+=Q_2/(2\zeta-2\chi/3-3e+3j/2+14/3)\), \(\chi=1-3j/(2\pi)\), written without inverting it. The degree-at-most-two polynomial \(K'-(2j/\pi)\mathcal T\) vanishes at 0 and 2, and its degree-two coefficient is \(-2\delta_+\). Thus the following exact class identity holds:
\[
 W_{\mathcal T}-V_{\mathcal T}w
       \equiv
       -\,\frac{\delta_+ X^2(X-1)(X-2)Q}
                     {6Q_2 Z_{\mathrm{sec}}}\pmod{\mathcal T}.
\]
The first five rows therefore have rank four exactly if
\(\bar\delta_+[\,X^2(X-1)(X-2)\bar Q\,]\ne0\) in the reduced monic quotient. When the late labels are disjoint in residue from \(1,Q\), the product class is a unit since \(\bar\pi\ne0\) and \(\mathcal T(2)=\pi Q_2/j\), so rank four is equivalent to \(\bar\delta_+\ne0\). A partial old-label collision need not make the product class zero; apply the polynomial class test rather than assuming distinctness.

If this late class vanishes, only the actual tenth read can resolve the remaining first-column dependence. With its independently paid integral \(X_{10}\) and \(V_{10}\), put \(W_{10}=P(X_{10})-m(X_{10})V_{10}\). The full six-row rank is four exactly when \(\bar W_{10}-\bar V_{10}\bar w(\bar X_{10})\ne0\); otherwise it is exactly three under the present harmonic guards. No inverse of \(V_{10}\), no square fit, and no rank consequence of an unearned tenth recovery are used. If any ingress guard of this proposition fails, the direct six-row test may still be used when its own guards hold. No broader chart or unrestricted stage bound changes.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
