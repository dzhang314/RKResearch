# The quadratic defect is killed by both ordinary and second-adjoint rows modulo the invariant line

**Theorem.** Suppose a real strict nineteen-stage tableau has ordinary order twelve, alignment \(bA=b(I-C)\), \((f_5,f_6)=(5,7)\), full spread \(F_6=F_5+CF_5\) and the actual late-surplus single-escape adjoint flag \(W=L_5=\operatorname{Ann}E_6,\ \dim(W+WC)=6,\ q=\dim(W/K)=4\). Write \(h=2b(I-C)A-b(I-C)^2\), \(B=\operatorname{diag}(b)\) and \(d=Ac-c^{\odot2}/2\). Then
\[
                          Bd\in K,\qquad h\odot d\in K.             \tag{1}
\]
In particular on every label other than the one numerical support label of \(K\), the original nonzero \(d\)-coordinates have **both ordinary weight and second-adjoint entry zero**. No neutrality or numerical seventh-rank premise is needed. If \(\dim E_7=16\), then
\[
                   \dim E_8=17,\quad\dim E_9=18,\quad
                   Bd=0,\quad h\odot d=0                          \tag{2}
\]
globally, including the exceptional \(K\)-fibre.

Consequently the entire \(r_f=5,q=4,d\notin U\) noncore chart is impossible (both numerical seventh ranks and either ordinary image). Here \(U\) denotes the maximal clock-invariant part of \(F_6\), \(r_f=\dim(F_6/U)\). In conjunction with the earlier [forward head ledger](../erk12-nineteen-late-surplus-forward-heads/README.md), the remaining length-four late-surplus possibilities all have \(d\in U\); the only remaining primal head lengths are 2, 4 or 5. This is not the unrestricted width-nineteen exclusion. The real ERK12 interval remains 19–20.

The proof uses the first **four measured nonhost** weighted adjoint clocks and the low-degree polynomial forced by the two ordinary and adjoint products. It does not need to enumerate clocks or invoke the protected fourth-adjoint-rank-four chart.

## 1. Genuine grade and clock constraints on the two products

Use \(Y=I-C\) in physical reflected units, and grades equal to rooted tree size minus one. By the [actual late-surplus ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md), \(K\) is a line on one numerical fibre. In the \(q=4\) case the one-clock second-adjoint possibility has already been excluded; the remaining \(h\) has at least six effective numerical labels modulo \(K\),
\[
 W=K+h\mathcal P_3(Y),\quad L_4=h\mathcal P_2(Y),\quad
 L_3=h\mathcal P_1(Y),\quad L_2=\mathbb Rh.
\]
In this notation \(K+h\mathcal P_3\) is a direct sum. On the exceptional numerical fibre the line \(K\) supplies the single possible independent restriction of \(W\) alongside \(h\).

We use only actual diagonal marking for the following numerical annihilator statements:
\[
 \operatorname{Ann}(E_6+CE_6+\cdots+C^jE_6)=K+h\mathcal P_{3-j}(Y)
             \qquad(0\le j\le3).
\]
Indeed a degree at most three multiplier of the effective head remains in \(W\) on multiplication by \(j\) marks exactly when its degree is at most \(3-j\), from first overflow and at least six effective labels. The invariant \(K\) contributes throughout; the largest needed first overflowing degree is four, below the number of effective sites. These numerical spreads lie in the actual \(E_{6+j}\).

The genuine order condition of total grade \(2+9=11\) gives \(Bd\in\operatorname{Ann}E_9\). Also \(h\) is a true second adjoint annihilating \(E_9\); multiplying a grade-seven numerical vector by the actual grade-two quadratic defect gives a grade-nine vector. Thus \(h\odot d\in\operatorname{Ann}E_7\). By the numerical marked spreads there are a scalar \(\gamma\) and a quadratic-or-lower scalar polynomial \(P\) such that
\[
                    Bd=\gamma h\pmod K,\qquad
                    h\odot d=hP(Y)\pmod K.                      \tag{3}
\]
In particular at **each physical coordinate outside the numerical support of \(K\)** with \(h_i\ne0\), one has \(d_i=P(Y_i)\) and \(b_i d_i=\gamma h_i\).

If \(\dim E_7=16\), its actual annihilator is \(h\mathcal P_2=L_4\) (rank three). Mark this once: the annihilator of \(E_7+CE_7\) is \(h\mathcal P_1\), because there are more than two distinct active sites. Its dimension two equals the true \(L_3\) rank, so \(E_8\) has dimension 17 with that annihilator. Mark once more for \(E_9\) of dimension 18 and annihilator \(\mathbb Rh\). In that case the reductions modulo \(K\) in (3) are exact equalities without any \(K\) correction, by these annihilator identities.

## 2. Four original nonhost weighted measurements

The [fibre-safe fifth-surplus necessity](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#2-a-forced-matched-inlet-then-the-spectral-veto) supplies its paid weighted comparison with \(\beta=bY=bA\), density parameter \(m=1\), and the matched nonunit inlet at reflected clock \(p\ne0\). This must be the support of the invariant line \(K\): the surviving fourth weighted residual has a nonzero contrast there with zero \(h\)-read, and off the one \(K\)-fibre it would be proportional to \(h\). In the paid comparison the terminal three actual active labels in reverse chronology are \(t,u,p\), distinct, with \(t\ne0\). At the first two the measured ratios are
\[
 \frac{\beta_t}{h_t}=-\frac1t,\qquad
 \frac{\beta_u}{h_u}=\frac{4t-2p}{t\Delta},\qquad \Delta=2p-4u\ne0.
\]
These are not ratios on an entire numerical fibre. They are the actual first read ratios at their indicated labels. The diagonal normalization preserves these ratios, equal-ratio copies retain the earlier reverse representative, and the single same-clock contrast at the host \(p\) leaves every nonhost measurement unchanged.

Use the exact affine \(Q\) of the [localized fifth-surplus comparison, §§2–3](../erk12-nineteen-aligned-fifth-localized-four-five/README.md); its \(m=1\) coefficients obey
\[
 Q(0)=\frac{pu}{2\Delta},\quad Q(t)=\frac{t-p}{4},\quad
 Q(u)=-\frac{4t-2p}{t\Delta}\frac{u(u-p)}4,\quad
 Q(p)=-\frac{p(p-t)(p-u)}{2t\Delta}\ne0 .
\]
Here \(Q\) denotes only this affine weighted-comparison polynomial, not the separate primal marker. The true compared row \(V_A=VA\) has the exact expression
\[
 (V_A)_i=(Y_i-p)\left[\beta_i Y_i(Y_i-p)/4+h_i Q(Y_i)\right].
\]
The two first genuinely new active \(h\)-labels after the matched inlet, say \(a_1,a_2\), exist because there are at least six active h-labels altogether. We need only the first two, not the unsupported continuation to a third additional active label. The cited local comparison proves \(V_A=0\) at their first active occurrences: it is zero at the first new label by predecessor support, and \(VD=0\) for \(D=AY-YA-A^2\) by the four distinct roots after killing its \(K\)-coefficient on the inlet contrast. Before the second new label, the repeated-peer argument in that source keeps \(V_A=0\) and all earlier nonzero \(V\) supported solely at the first new label, so \((a_2-a_1)(V_A)_{a_2}=0\). Both new labels are nonzero: at a new zero the \(V_A=0\) equation would imply \(Q(0)=0\), hence \(u=0\), contradicting newness. These parts of the localized proof apply regardless of how many further active labels exist, and do not assume \(V_A\) vanishes globally.

At either new label the true measured ratio is therefore
\[
                      \frac{\beta_i}{h_i}
                     =-\frac{4Q(Y_i)}{Y_i(Y_i-p)}.
\]
This formula also holds at the initial \(t\), and at the initial \(u\) if \(u\ne0\), by their calibrated \(Q\)-readings. Thus we have this *same* four-label ratio law at distinct nonhost \(t,u,a_1,a_2\), excluding \(u\) from the formula if it is zero. Every one of these ratios is the ratio of an original physical \(\beta,h\) read: no later weighted fourth-cost row is advanced in a shortened tableau, and the sole contrast change at \(p\) cannot alter these nonhost ratios. In particular (3), which is an original-coordinate statement, applies at these measurements.

## 3. The ordinary coefficient \(\gamma\) must vanish

Suppose first \(\gamma\ne0\). At each of the indicated active nonhost physical sites, \(b_i d_i=\gamma h_i\ne0\), so \(b_i\ne0\). If its reflected clock is nonzero, the measured ratio \(\beta_i/h_i=Y_i b_i/h_i\) is also nonzero. Combining the ratio law with (3) gives
\[
                      4Q(X)P(X)+\gamma X^2(X-p)=0               \tag{4}
\]
at each such nonzero measured label.

If \(u\ne0\), all four labels \(t,u,a_1,a_2\) are distinct and nonzero. The polynomial in (4) has degree at most three, hence it must be identically zero. This is impossible: if \(Q\) is constant, the degree-three coefficient is \(\gamma\ne0\); if \(Q\) is affine nonconstant, its unique root would have to be 0 or \(p\) by the identity, but \(Q(0),Q(p)\ne0\) in the case \(u\ne0\).

If \(u=0\), then \(\beta_u=0\) by its definition, and the calibrated ratio gives \(p=2t\). Thus \(Q(0)=0,Q(t)=-t/4\), so \(Q(X)=-X/4\). At the three distinct nonzero reflected labels \(t,a_1,a_2\), divide (4) only by \(X\ne0\); it forces \(P(X)=\gamma X(X-p)\) at three labels. The degree-two polynomials are therefore identical. In particular \(P(0)=0\). But the actual active \(u=0\) label is off the nonzero host \(p\), so its genuine \(d\)-read is \(P(0)=0\) by (3), and its nonzero \(\gamma h_u\) cannot equal \(b_u d_u=0\). This is a contradiction independent of the ordinary weight at the numerical unit. Both cases exclude \(\gamma\ne0\).

## 4. The polynomial \(P\) must vanish

We have \(Bd\in K\). Thus on each nonhost measurement with both \(h_i\ne0\) and \(b_i\ne0\), the value \(d_i=P(Y_i)\) is zero. At least three distinct **nonzero** measured labels of precisely this kind exist:

* \(t\) always qualifies by the nonzero measured ratio \(-1/t\).
* If \(u\ne0\) and its ratio is nonzero, it qualifies. At least one of the two \(a_1,a_2\) also qualifies, because the genuine nonzero affine \(Q\) has at most one root.
* Otherwise \(p=2t\), by the ratio formula and, at \(u=0\), by \(\beta_u=0\). In that case \(Q(u)=0\) (the displayed calibrated \(Q(u)\) formula includes zero), while \(Q(t)=-t/4\ne0\). So \(Q\) has its sole root at \(u\), and both distinct new labels \(a_1,a_2\) qualify.

Hence \(P\) has three distinct roots. Its degree at most two forces \(P=0\), proving \(h\odot d\in K\). This completes (1) for both \(\dim E_7=15,16\). In the latter case (3) holds without any \(K\) correction, giving (2).

## 5. Exclude the noncore quadratic in the five-head forward chart

Suppose \(r_f=5\) and \(d\notin U\). The actual forward one-escape shape is \(F_6=U+w\mathcal P_4(C)\), with at least six effective primal labels by noninvariance. The four additional true marks of \(d\) in \(F_6\) show its nonzero head coefficient is constant: if it had positive degree \(j\le4\), marking it \(5-j\le4\) times would produce an overflow of degree five, which cannot agree with a quartic on at least six effective labels. Thus choose \(d\) itself as forward head, giving \(F_6=U+d\mathcal P_4(C)\).

The actual product \(BF_5\subset W\) and full spread give \(BF_6\subset W+WC=K+h\mathcal P_4(C)\). Its invariant part is precisely \(K\), by the at least six effective dual labels. Consequently \(BU\subset K\). By (1), \(Bd\in K\); all its polynomial marks are in \(K\), so \(BF_6\subset K\): neutrality, obtained here without assuming it.

Now use the [neutral pairing census, §§1–2](../erk12-nineteen-full-spread-neutral-head-census/README.md), as re-earned for the actual late-surplus spaces in the [forward head theorem](../erk12-nineteen-late-surplus-forward-heads/README.md). For clarity its needed fact is this: at every effective primal label \(a\), \(h\,d^a\ne0\). If it were zero, the genuine localized \(d^a\) would annihilate \(h\mathcal P_3\) and also \(K\) (since \(d\in F_6\) and \(K\) is local). Hence \(d^a\in W^\perp=E_6\). Its ordinary localized read is zero by neutrality, and its physical origin coordinate is zero. The anchored scalar Gram argument, using the six ordinary marked moments, makes it a true \(F_6\) pure, hence an invariant localized vector in \(U\). This contradicts effectiveness. There are at least six such labels (the full neutral census gives \(r_f+q=9\)).

But \(h\odot d\in K\) from (1) is supported at just one numerical label; at any other effective label \(h d^a=0\). This is an immediate contradiction. Thus the entire noncore quadratic case at \(r_f=5,q=4\) is excluded, without a numerical seventh-rank assumption.

For \(r_f\le4\) the same genuine four-mark overflow already forces \(d\in U\); \(r_f=1,3\) were excluded by the original forward head theorem, as were \(r_f=6,7\) for this adjoint length. This proves the stated remaining scope. The accompanying replay checks the new affine comparisons and the exact degenerate unit-label identities. No native Lean or unrestricted lower-bound claim is made.
