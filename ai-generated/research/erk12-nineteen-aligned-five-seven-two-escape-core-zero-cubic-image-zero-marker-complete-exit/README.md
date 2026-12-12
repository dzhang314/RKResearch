# The zero terminal-marker multiplier is impossible in the six-quiet core

**Theorem.** In the real strict width-nineteen ordinary ERK12 aligned full-spread two-escape multiclock chart with the genuine core cubic structure, \(Bv=0\) and \(\lambda=\mu=0\), the terminal-marker coefficient \(N_1\) cannot be identically zero. This excludes the entire zero-marker branch of the six-quiet inventory. The nonconstant affine marker sharing an interior \(D_5\)-root remains open here; the unrestricted real ERK12 interval is still **19–20**. The proof uses the original tableau and exact arithmetic, not a native Lean certificate.

The [clean seventh theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-clean-seven-complete-exit/README.md) already treats \(v_7=0\). For \(v_7\ne0\), the [mixed inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md) establishes the normalized harmonic raw sites \(1,2,S,R\) on physical 3,4,6,7, with an additional clean5 at 2. There is just one raw and one clean at physical8/9, followed by a clean10. At distinct eighth/ninth clocks the tap \(N_{98}\) is zero. We exclude the distinct and equal clocks separately.

Write \(t=c_5/2=c_3\), \(a\) for the clean normalized clock in 8/9, \(x\) for the raw one, \(b\) for the clean normalized clock at 10. Put
\[
 e=S+R,\quad h=SR,\quad q(X)=X^2-eX+h,\quad
 f(X)=X^2(2-X),\quad T(X)=3X^2-15X+20,\quad
 \mathcal V(X)= f(X)-4(X-1)q(X)/q(2).
\]
The true \(S,R\) are distinct, nonzero and different from 1 and 2. The clean labels lie in \(t^{-1}F_{\rm mark}^{-1}(0)\), where \(F_{\rm mark}(X)=XD_5(X)\). Keep the paid input, grade-six forms and corrected driver of the mixed inlet. In formulas below \(F_0=X^5,\ F_+=X^5+X^2V,\ F_*=\tfrac32F_++W\); their affine coefficients have \(L_0(2)=-1,L_+(2)=2,L_*(2)=3\) and \(L_*'(X)=1\).

## 1. Distinct eighth/ninth clocks

There is no stage 8-to-9 tap. So \(a\ne0,2\), since otherwise the clean row is the earlier padded one. Each row is the old five-input reconstruction, and both must give the same grade-six affine slopes. The respective \(L_+\) slopes from a clean clock \(a\) and from a raw clock \(x\) are
\[
 \ell_c=\frac{2(a-2)^2}{T(a)},\qquad
 \ell_r=\frac{2x(x-2)^2}{\mathcal V(x)+xT(x)}.
\]
The nonzero calibration in the mixed inlet justifies both formulas on these actual rows. Thus \(x\ne0\). For both statuses the ratio of the \(L_0\) slope to the \(L_+\) slope at a label \(z\) is
\[
                       \frac{2z^2-3ez+2z+3h}{2z(z-2)} .
\]
Equate the ratio at \(a,x\) and use \(x\ne a\); also equate \(\ell_c,\ell_r\). After clearing the already earned denominators the exact two linear equations in \(e,h\) are
\[
 \begin{split}
  aex-ah-2ax-hx+2h&=0,\\
  \big[(a-2)^2(f(x)+xT(x))-x(x-2)^2T(a)\big]q(2)
                  -4(a-2)^2(x-1)q(x)&=0.
 \end{split}
\]
Let
\[
 \begin{split}
 \Delta&=(a^2-7a+12)x^2+(a^2+4a-20)x-8(a^2-3a+1),\\
 E&=2(a^2x^2-a^2x-6a^2-9ax^2+14ax+16a+16x^2-32x),\\
 H&=-4ax(a-2)(x-1).
 \end{split}
\]
All three Cramer determinants have the common prefactor \(-x(a-2)(x-2)\), with quotients \(\Delta,E,H\). In particular \(h\Delta=H\ne0\), since the raw clock also avoids 1 and 2. So \(e=E/\Delta,\ h=H/\Delta\), without division by a possible exceptional \(a+x-2\).

The clean tenth row sees the two original distinct donors \(a,x\) with their base \(W_0\) values because there is no earlier intervening tap. Divide each of their added columns by its nonzero factor \((z-2)(V_z-f(z))\), with \(z=a,x\). In the \(F_+,F_*\) rows these two entries are, respectively,
\[
          z-1-\tfrac54\ell_c(b-2),\qquad \tfrac54(z-b).
\]
Their two-by-two determinant is \(\tfrac54(a-x)[1-b+\tfrac54\ell_c(b-2)]\). For \(b=2\) the bracket is \(-1\), for \(b=a\) it is \(-a(a^2-6a+10)/(2T(a))\), and for \(b=0\) it is \(a(5-2a)/T(a)\). The last is nonzero at all twenty fixed ordered pairs by the good-place check. Hence a repeated clean \(b=0,2,a\) would force both actual new taps zero, giving the known padded row.

For a fresh \(b\), append the base residual to the two rebated donor columns, using rows \(F_+,F_*,F_0\). After Cramer substitution the exact determinant is
\[
 -\frac{5b^2(x-a)(a-b)(b-2)(x-1)}{24T(a)\Delta}\,\Pi(a,b,x).
\]
The normalized old donor groups and the residuals are the actual ones, not independent test data. The replay derives this identity directly from the old five inputs. The polynomial \(\Pi=\Pi_0+\Pi_1 x\) has
\[
\begin{split}
 \Pi_0={}&b[3a^3(b^2-7b+16)-2a^2(3b^2-38b+124)
                 -4a(8b^2-9b-80)+24b(3b-10)],\\
 \Pi_1={}&6a^3(b^2-5b+4)-3a^2(3b^3-3b^2-38b+36)\\
          &\qquad +2a(24b^3-83b^2-8b+60)-8b(8b^2-33b+25).
\end{split}
\]
All displayed external factors are nonzero. At split prime 1697, each of the sixty ordered distinct fixed tuples \((2t,ta,tb)\) has unit \(\Pi_1\), so an actual \(x=-\Pi_0/\Pi_1\) and the two Cramer values are integral at the place. The replay checks their guards; the monic \(q\) also has simple roots and avoids \(0,1,2,x\) there.

The true marker has \(\mathcal M(X)=(X-2)m_2(X)\). At \(S,R\) the harmonic values give \(m_2(X)=-F_{\rm mark}(tX)/[X^2(X-2)^2]\); moreover \(m_2(1)=-F_{\rm mark}(t)\). Thus \(m_2\) is recovered by reducing the rational expression modulo \(q\) and adding a multiple of \(q\) fixed by its value at 1. All these operations are valid at the place, since \(q(0),q(1),q(2)\) are units. Each of the sixty reconstructed \((a,b,x,e,h)\) gives a nonzero residue of \(F_{\rm mark}(tx)-\mathcal V(x)(x-2)m_2(x)\), contradicting the actual raw marker. The program also separately assembles the original row matrices at 10 and verifies the reconstruction for both orders of \(S,R\) and of the clean/raw donors. Thus all distinct-clock cases are excluded.

## 2. A common eighth/ninth clock

Now \(x=a\), and \(a\ne0,1,2,S,R\) because the nonzero-\(V\) site uses a new clock and the clean site is fixed. The raw and clean base slopes at this clock are *not* equal: their \(L_+\) slopes differ by
\[
 -\,\frac{2(a-2)^2\mathcal V(a)}
              {T(a)[\mathcal V(a)+aT(a)]}\ne0.
\]
Thus the actual ninth tap is nonzero. But the slope ratio \(L_0'/L_+'\) is the same for the two statuses, namely the ratio above with \(z=a\). In view of the two true receiver equations, the original extra donor column must have this same ratio between its \(F_0,F_+\) entries. Using its genuine \(f\)-read and \((a-1)V_8\) driver rebate gives the following exact necessary equations, verified symbolically:
\[
 \begin{array}{ll}
 \text{clean first:}&a^2(e-2)-2(a-1)h=0,\\
 \text{raw first:}&(2a^3+a^2-4a)e+(-a^3+2a^2-6a+6)h-8a^3+10a^2=0 .
 \end{array}
\]

The two raw/clean shared hosts 2 and \(a\) are roots of the true \(\mathcal M\). Write
\[
 Q(X)=F_{\rm mark}(tX)/[X(X-2)(X-a)]
      =\alpha_0+\alpha_1 X+\alpha_2 X^2+\alpha_3 X^3.
\]
Then \(\mathcal M(X)=(X-2)(X-a)[Q(1)+\gamma(X-1)]\). At the harmonic labels \(S,R\), the marker says \(Q(X)+X(X-2)[Q(1)+\gamma(X-1)]=0\). This polynomial vanishes also at 1; division by \(X-1\) gives a quadratic with leading coefficient \(\alpha_3+\gamma\), linear coefficient \(\alpha_2+\alpha_3+Q(1)-2\gamma\), and constant term \(-\alpha_0\). Since its roots are \(S,R\) and \(h\ne0\), it is exactly \(-\alpha_0 q(X)/h\). Consequently
\[
                    e=2+mh,\qquad m=(\alpha_2+3\alpha_3+Q(1))/\alpha_0.
\]
The nonzero \(\alpha_0\) is earned from the simple origin root of \(F_{\rm mark}\); it and all labeled fixed denominators are units at 1697.

* In the clean-first case these equations require \(a^2m=2(a-1)\). All twenty fixed pairs \((2t,ta)\) violate it at the good place, so no such arrangement exists.
* In the raw-first case put \(P=2a^3+a^2-4a,\ Q_0=-a^3+2a^2-6a+6\). The same relation recovers \(h=4a(a-1)(a-2)/(Pm+Q_0)\) and then \(e\). All twenty fixed pairs give a unit denominator, simple \(q\)-roots, and nonzero residues for every raw-stage and ninth-tap denominator. The stage-8 paid inverse and its three affine calibrations give its original row. The actual stage-9 tap is recovered with the \(F_+\) column and known nonzero coefficient; its five old taps and \(W_9\) are then calculated with the true driver input \((a-1)V_8\). The replay verifies all three original grade-six rows at this stage.

  At each possible clean clock for stage 10, assemble the actual paid input rows on physical3–9 and the three original grade-six rows with coefficients \(f-L_F(b)(X-1)V\). The augmented right side is the true \(g(b,0),s_F(b)\). For repeated \(b=0,2,a\) the seven donor columns have full rank, so the known earlier padded row is forced and width drops. At the three other fixed clocks the eight-column augmented matrix has full rank, ruling out a solution. For both orders of the simple \(S,R\) roots there are 120 repeat and 120 fresh original-matrix checks, all exact.

The residues of 1697 represent every possible ordered fixed assignment: the five simple split \(D_5\)-roots are \(216,337,849,1361,1482\). Unit reconstruction and the original rank checks lift the negative decisions to characteristic zero. No step assigns a residue to an unconstrained coefficient. The two mixed cases, together with the clean seventh exclusion, cover every \(N_1=0\) tableau in the stated six-quiet chart.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
