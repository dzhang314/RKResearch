# Two distinct off-score raws cannot both precede the second positive score after first score 11

**Result.** Assume the real strict ordinary nineteen-stage ERK12 with original protected full-spread, escaping, neutral six-root nonidentity hypotheses of the [actual six-root census](../erk12-nineteen-protected-four-four-neutral-six-root-late-suffix/README.md). Suppose the first positive honest score is physical 11 and both later retained raws have distinct reflected labels outside the five positive scores. If physical 12 is one of those raws, physical 13 cannot be the other raw. Both endpoint raw-clock possibilities are included. This does not decide the distinct raw-12 case with a score at 13.

Only original 18 is omitted. Denote the actual raw clocks at 12 and 13 by \(\delta,\tau\), respectively, and the four positive scored labels strictly after them by \(\mathcal Y\), all distinct and nonzero. The first positive score is at \(x\notin\mathcal Y\). Both raws have zero ordinary weight and nonzero signed read. On actual comparison rows use the [original-paid reflected rule](../erk12-nineteen-protected-four-four-neutral-zero-complete-early-external/README.md#1-the-projection-does-not-move-the-initial-physical-rows), \(b\rho+sP_2\mapsto bJ\rho+sQ_3,\ \rho\in YP_3\). This is not a prefix order assertion.

## 1. Two genuine raw-root cuts

Let \(T_4=\prod_{y\in\mathcal Y}(Y-y)\), \(V_y=-s_y/b_y\ne0\) at the four positive scores, and \(r_y=1/(V_yT_4'(y))\). Use
\[
 m_j=\sum r_y y^j,\qquad n_j=\sum\frac{r_y y^j}{y-\tau},\qquad
 e_j=\sum\frac{r_y y^j}{y-\delta}.
\]
The corresponding linear functionals on scalar polynomials are \(\ell_0,\ell_\tau,\ell_\delta\). All three weights have four nonzero entries on distinct nonzero sites, so none of the anchored four-term moment vectors is identically zero.

Cut through actual raw 13. Initial quadratic interpolation of \(\rho(y)/V_y\) at the four still omitted scores is exactly \(\ell_0(\rho)=0\). The actual strict advance at the last raw \(\tau\) gives a root in its cubic correction, so dividing by \(Y-\tau\) forces \(\ell_\tau(J\rho)=0\). Thus on \(YP_3\), \(\ell_\tau\circ J=\gamma\ell_0\). Now cut through actual raw 12. The postponed real \(\tau\) contributes an actual initial root, so the affine quotient conditions are \(\ell_\tau(\rho)=\ell_0(\rho)=0\). The advanced correction vanishes at both actual raws, \(\tau\) omitted and \(\delta\) included last; with their two factors divided its measured score values have degree at most one. Consequently \((\ell_\tau-\ell_\delta)(J\rho)=0\) on that initial kernel. Since \(\ell_\tau J\) already vanishes there, \(\ell_\delta J\) is in the span of \(\ell_0,\ell_\tau\). Overlap of the moments gives, for \(j=1,\ldots,4,\ k=j+1\),
\[
             n_{j+1}=k\gamma m_j,\qquad
             e_{j+1}=k(A m_j+B n_j),\qquad
             n_{j+1}=m_j+\tau n_j,\qquad
             e_{j+1}=m_j+\delta e_j .                            \tag{1}
\]
The last two identities hold at every index by the exact finite sums. Here \(\gamma\ne0\), since otherwise \(n_2,\ldots,n_5=0\), impossible on four distinct nonzero sites.

## 2. Exhaust the scalar moments without discarding either endpoint

If \(\tau\ne0\), (1) gives \((k\gamma-1)m_j=\tau n_j\), and \(n_j=(k-1)\gamma m_{j-1}\) for \(j\ge2\). Hence the zero moments form an initial block. Put \(A'=A-B/\tau,\ B'=B\gamma/\tau\); then \(e_{j+1}=k(A'+kB')m_j\). If \(m_2,m_3,m_4\) are all nonzero, the overlap of the two \(e\) expressions gives
\[
       \tau\gamma[k(A'+kB')-1]
           =\delta(k\gamma-1)[A'+(k-1)B']\qquad(k=3,4,5).
\]
As a quadratic identity its top and linear coefficients give \(B'=A'=0\) (since \(\tau\ne\delta\)); the constant then contradicts \(\tau\gamma\ne0\).

Write \(\sigma_1,\ldots,\sigma_4\) for the elementary symmetric functions on the four genuine later positive labels. If the first nonzero \(m_j\) is \(m_4\), then \(\gamma=1/5\) and \(n_1,\ldots,n_4=0\), impossible. The remaining zero pattern is \(m_1=m_2=0,\ m_3\ne0\), giving \(\gamma=1/4,\ n_1=n_2=n_3=0,\ n_4=m_3\). The fixed four-node recurrence \(n_5=\sigma_1n_4\) and (1) give
\[
                       m_4=\tfrac45\sigma_1m_3,\qquad \tau=\sigma_1/5.
\]
If \(\delta\ne0\), then \(e_2=e_3=0\) from (1), \(e_1=0\) by overlap, \(e_4=m_3\), and \(e_5=\sigma_1m_3=m_4+\delta m_3\). This forces \(\delta=\tau\), forbidden. Thus this branch requires \(\delta=0\).

If instead \(\tau=0\), then \(\delta\ne0\) and \(n_{j+1}=m_j\). Therefore exactly one \(m_r\) among \(m_1,\ldots,m_4\) is nonzero. Since \(n_j=m_{j-1}\), equations (1) give \(e_{j+1}=k(A m_j+B m_{j-1})\). The fixed relation \(m_4-\sigma_1m_3+\sigma_2m_2-\sigma_3m_1+\sigma_4m_0=0\) makes \(m_0\ne0\) in each of these four singleton cases, since \(\sigma_i>0\).
* \(r=4\): \(e_3=e_4=0\), then \(e_2=0\) and \(e_1=0\) by overlap and \(\delta\ne0\), contrary to the four-site rank.
* \(r=3\): \(e_3=0\) gives \(e_2=0\), hence \(B=0\); then \(e_4=m_3\) and \(e_5=\delta m_3\ne0\), contradicting \(e_5=5B m_3\).
* \(r=2\): \(e_5=0\) gives \(e_4=0\) and \(B=0\); then \(e_2=0,\ e_3=m_2\), contradicting \(e_4=\delta e_3\).
* \(r=1\): \(e_4=e_5=0\) give \(e_3=e_2=0\), leaving \(e_1=-m_1/\delta\ne0\); the four-node characteristic relation gives \(e_5=-\sigma_4 e_1\ne0\), contradiction.

## 3. The last moment pattern contradicts actual strict support

In the only remaining pattern \(m_1=m_2=0,\ m_4=(4/5)\sigma_1m_3\), anchored four-node Vandermonde gives \(r_y y=(A_0y+B_0)/T_4'(y)\); the next two moments fix \(A_0=m_3\ne0,\ B_0=-\tau m_3\). Hence \(1/V_y=m_3(y-\tau)/y\). Choose the genuine row \(\rho=Y^2,\ P=m_3Y(Y-\tau)\) through first score \(x\): it cancels the four later positives and both raw labels \(0=\delta,\tau\). The exact cubic advanced correction is determined by the four later scores and is \(Q=m_3Y^2(Y-\tau)/3\). Thus this true row advances to its own reflected marking \(Y/3\) on **all** coordinates. Its strict zero at the included first score \(x>0\) also forces the initial row zero there.

The initial and advanced rows have identical raw zero sets. At a latest actual raw with nonzero \(P\), ordinary score zero and nonzero signed read would give nonzero advance at that same row, contrary to strictness. There must be such a raw because the six nonaccessory raw clocks are distinct whereas the zero set has size two. This excludes the scalar exception and the whole both-early chronology. This is an exact written argument with no new finite arithmetic or Lean claim.
