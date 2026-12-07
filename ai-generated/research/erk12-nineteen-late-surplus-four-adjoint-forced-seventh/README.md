# The localized fourth-length adjoint forces the extra seventh pure

**Theorem.** Let a real strict nineteen-stage ordinary rooted order-twelve explicit tableau have alignment \(bA=b(I-C)\), true ranks \((f_5,f_6)=(5,7)\), full spread \(F_6=F_5+CF_5\), and the actual late fifth-adjoint surplus with one clock escape. Write \(W=L_5=\operatorname{Ann} E_6\), \(K\) for its maximal clock-invariant part, and suppose \(q=\dim(W/K)=4\). Then the nonzero line \(K\) necessarily satisfies
\[
                               KA\not\subset W .
\]
Consequently the actual numerical and pure ranks must be
\[
\begin{array}{c|rrrrr}
j&6&7&8&9&10\\\hline
\dim E_j&14&16&17&18&19\\
f_j&7&10&12&14&16.
\end{array}
\]
In particular the entire numerical seventh-rank-fifteen alternative is impossible, for every primal head and ordinary coupling at \(q=4\). Together with the [quadratic support theorem](../erk12-nineteen-late-surplus-four-head-quadratic-support/README.md), this gives the exact original-coordinate identities \(b\odot d=h\odot d=0\), where \(d=Ac-c^{\odot2}/2\), \(h=2b(I-C)A-b(I-C)^2\). The unrestricted real ERK12 interval remains 19–20.

The new obstruction is a comparison of the values and derivatives of two degree-at-most-four polynomials at a mandatory numerical clock. Their four common roots arise from the actual first four nonhost active labels. The proof never advances a fourth-cost weighted state in a shortened comparison.

## 1. Actual weighted inlet, and the first two new labels

We use row notation, with \(Y=I-C,\ \beta=bY=bA,\ h=2\beta A-\beta Y\). A row advance is multiplication on the right by \(A\); chronological predecessors of a receiver \(i\) in the reversed physical order are the indices \(j>i\). All rows, including \(K\), below are on the original nineteen coordinates. Grade is rooted size minus one.

The [late-surplus ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md) and [single-clock exclusion](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md#actual-single-escape-consequences) give
\[
 W=K+h\mathcal P_3(Y),\quad \dim K=1,\quad
 L_4=h\mathcal P_2(Y),\quad L_3=h\mathcal P_1(Y),\quad L_2=\mathbb Rh .
\]
Here \(K=\mathbb R k\) is supported on one numerical label, and \(h\) is active on at least six distinct labels, with at least six effective labels modulo \(K\). Thus a degree-at-most-three head multiplier cannot vanish on four distinct genuine active labels unless it is zero. The sum defining \(W\) is direct. A row is active at a label if it has a nonzero individual coefficient there; no inference about its pooled coefficient is made.

By the [paid fibre-safe inlet](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#2-a-forced-matched-inlet-then-the-spectral-veto) the first three distinct active labels in the reversed scan are \(t,u,p\) in that sequence, where \(p\) is the support label of \(K\), \(p,t\ne0\) and \(p,u,t\) are distinct. That scan deletes only sites with \(\beta=h=0\) or equal normalized active repeats; before its first offending quiet score or unequal-ratio active repeat at the host \(p\), every other retained site is one of the three measured active representatives. Thus, on the *original* prefix through this offending peer, the only active/scored labels are \(t,u,p\); at each \(t,u\) the ratio \(\beta/h\) is constant among its nonzero reads; and there are two actual independent \((\beta_i,h_i)\) pairs at \(p\). These last statements follow directly from which sites the scan removes: discarded equal-ratio peers retain exactly the ratio of their earlier representative, and a quiet score is not removed. The host of the offending contrast must be the support of \(K\); otherwise the genuine fourth weighted residual, lying in \(W\), would be proportional to \(h\) on its fibre. This uses the original paid fourth-read comparison, not an ordinary rooted equivalence after the fold.

The [localized weighted calculation](../erk12-nineteen-aligned-fifth-localized-four-five/README.md), at density parameter \(m=1\), gives the original inlet ratios and nonzero denominator
\[
 \Delta=2p-4u\ne0,\qquad r_t=-1/t,\qquad r_u=(4t-2p)/(t\Delta).
\]
In particular \(r_t-r_u=4(u-t)/(t\Delta)\ne0\). Define the two actual weighted rows
\[
\begin{aligned}
 V&=(Y-pI)\left[\beta(Y-pI/2)+h(1-p/(2t))\right],\\
 T&=(Y-pI)\left[\beta+h\left(1/t+4(Y-tI)/(t\Delta)\right)\right].
\end{aligned}
\]
Multiplication by the diagonal expressions is on the row entries. Put
\[
 J_V(X)=X(X-p)^2/4,\quad J_T(X)=X^2/3-pX/2,\quad
 R_0(X)=(4X-2p)/p^2 .
\]
Their genuine advances have the exact forms
\[
 VA=\beta J_V(Y)+h(Y-pI)Q(Y),\qquad
 TA=\beta J_T(Y)+hS_3(Y)+\eta k,                         \tag{1}
\]
where \(Q\in\mathcal P_1,\ S_3\in\mathcal P_3\). Indeed \(V\) has weighted extra cost two and \(T\) extra cost three, and their advances cost three and four respectively, relative to \(\beta\) of grade one. The first residual in (1) is in \(L_4\); at the first active \(p\) its value is zero by strictness and \(J_V(p)=0\). Thus its polynomial correction has the factor \(X-p\); the measured \(t,u\) values give exactly
\[
 Q(t)=(t-p)/4,\quad Q(u)=-r_u u(u-p)/4,\quad
 Q(0)=pu/(2\Delta),\quad
 Q(p)=-p(p-t)(p-u)/(2t\Delta)\ne0.                     \tag{2}
\]
The second residual is in \(L_5=W\), with no claim of a lower grade for the \(k\)-part. All these identities are on the original rows: before and through the offending peer, \(V,T\) vanish, as can be checked using \(r_t,r_u\), the common host factor, and \(\beta=h=0\) at the removed silent coordinates.

For precision, the first part of the original reverse induction can be reproduced without retaining a folded matrix. Until the first new \(h\)-active label \(a\notin\{t,u,p\}\), both \(V,T\) and their advances are zero. At a new physical receiver all preceding \(V,T\) are zero, hence both advances zero. The first equation in (1) forces a repeated nonzero nonhost active ratio to be its measured one; a quiet scored nonhost with nonzero clock is impossible, and at a unit \(\beta=0\). If an old active unit exists it is \(u=0\), so \(r_u=0\); there \(V,T\) vanish. At the host the displayed factors make \(V,T\) zero without any ratio assumption. This proves the assertions through the first \(a\), including \(VA=TA=0\) at \(a\). That \(a\) is nonzero follows from (2), since a new zero with \(VA=0\) would give \(Q(0)=0\) and hence \(u=0\). At this genuinely new label the calibrated comparison gives
\[
 \frac{\beta_i}{h_i}=-\frac{4Q(a)}{a(a-p)},\qquad
 V_i/h_i=\frac{p^2(a-t)(a-u)}{a t\Delta}\ne0 .           \tag{3}
\]
The formulas follow by direct substitution into (1) and \(V\).

At the two independent host reads, \(TA=0\) and \(J_T(p)=-p^2/6\ne0\) in (1) show \(\eta\ne0\) and that \(k,h\) have independent reads on this pair. For \(D_0=AY-YA-A^2\), the true row \(VD_0\) has weighted cost four and zero scalar model. It therefore lies in \(W=K+h\mathcal P_3\). Every term vanishes on the entire original prefix through the first \(a\) because all strict predecessor \(V\)-reads are zero. Its \(K\)-coefficient is zero from the two independent host reads, and its polynomial coefficient vanishes at the four distinct active labels \(t,u,p,a\). Hence
\[
                              VD_0=0
\]
on the entire original tableau.

The scalar comparisons also give the exact identity \(T=VR_0(Y)-16 VA/p^2\); using \(VD_0=0\) yields
\[
                     TA=(VA)R_0(Y)-20(VA)A/p^2.         \tag{4}
\]
For \(x\ne0,p\), the scalar coefficient \(J_T(x)-R_0(x)J_V(x)\) is nonzero:
\[
 J_T(x)-R_0(x)J_V(x)
             =-x^2(6x^2-15px+10p^2)/(6p^2).
\]
The quadratic discriminant is \(-15p^2<0\), and its leading coefficient is positive.

Continue the original chronology until the second new \(h\)-active label \(b_*\notin\{t,u,p,a\}\). Such a label exists because \(h\) has at least six active labels. At each receiver before \(b_*\), all preceding \(VA\)-reads are zero, so \(TA=R_0(Y)VA\) there by (4). If the label is an old nonunit nonhost, subtract \(R_0(Y)VA\) from the second equation in (1); since the scalar coefficient just displayed is nonzero and the \(h\)-coefficient is already calibrated at an old active representative, its ratio is forced again. Quiet scored nonhost sites are excluded by that same coefficient. The possible old unit \(u=0\) has both \(\beta=0,Q(0)=0\); at the host (1) gives \(VA=0\). Silent sites outside these labels have zero reads. This proves \(VA=TA=0\) throughout this prefix. Every nonzero predecessor \(V\)-read before the first \(b_*\) is on the one label \(a\). Therefore at \(b_*\) the actual equation \(VD_0=0\) reads \((b_*-a)(VA)_i=0\), as \(VYA=a\,VA\) there and every predecessor \(VA\) is zero. Thus \(VA=TA=0\) at \(b_*\) as well. It is nonzero by the same new-unit guard and has ratio \(-4Q(b_*)/[b_*(b_*-p)]\).

We have proved, **on all original reads** through this receiver, that \(VA=TA=0\). Nonhost active reads are at \(t,u,a,b_*\), with the common law \(r_x=-4Q(x)/[x(x-p)]\) wherever \(x\ne0\); when \(u=0\), its actual ratio is zero. Crucially, \(V\) on all predecessor \(a\)-reads has the single nonzero amplitude ratio in (3). No extension of this chronology beyond \(b_*\) is needed.

## 2. Compute the original advance of the invariant line

On the entire host portion of this prefix, the second equation of (1) and \(TA=0\) show that a nonzero scale \(\sigma\) of \(k\) satisfies
\[
                  \sigma_i=\beta_i-\lambda h_i
                  \quad(Y_i=p),\qquad
                  S_3(p)=\lambda p^2/6 .                        \tag{5}
\]
Here specifically \(\sigma=-\eta k/J_T(p)\) and \(\lambda=-S_3(p)/J_T(p)\). This uses \(\eta\ne0\) established above. Off the host \(\sigma=0\) exactly. In particular (5) is valid at **every original host predecessor**, even if a comparison would have suppressed that coordinate as equal-ratio or silent.

We use the following genuine lower paid identities, not a fitted or compressed advance:
\[
 \beta A=(\beta Y+h)/2,\quad
 (\beta Y)A=\beta Y^2/3+hP_1(Y),\quad
 hA=hA_1(Y),\quad
 (hY)A=hA_2(Y),                                             \tag{6}
\]
for \(P_1,A_1\in\mathcal P_1,\ A_2\in\mathcal P_2\). They have grades at most four and follow from the weighted scalar primitive and \(L_3,L_4\).

At an original receiver through the first \(b_*\), write \(x=Y_i\), and \(H_y=\sum_{j>i,\ Y_j=y}h_j A_{ji}\) for each relevant predecessor label \(y\). Define \(B_y\) analogously using \(\beta_j\). Equations (3) and \(VA=0\) imply \(H_a=0\), and also \(B_a=0\) because the ratio is fixed at \(a\). This accounts for every predecessor at the new label, not merely its first physical occurrence. There are no predecessors at a later new label. All other nonzero predecessor reads of \(h,\beta\) occur at \(t,u,p\); moreover \(B_t=r_t H_t,\ B_u=r_u H_u\). Subtracting \(p\) times the first identity of (6) from the second, and \(p\) times the third from the fourth, gives
\[
\begin{aligned}
 (t-p)r_t H_t+(u-p)r_u H_u
     &=\beta_i J_T(x)+h_i(P_1(x)-p/2),\\
 (t-p)H_t+(u-p)H_u
     &=h_i(A_2(x)-p A_1(x)).
\end{aligned}                                                   \tag{7}
\]
Both equations eliminate the entire host contribution irrespective of its varying \(\beta,h\) ratios. The coefficient determinant is nonzero, since \(p,t,u\) are distinct and \(r_t\ne r_u\). Hence each of \(H_t,H_u\) is a constant multiple of \(\beta_i J_T(x)\) plus \(h_i\) times a polynomial of degree at most two, with coefficients fixed for the full prefix.

Now (5) gives the actual advance of \(\sigma\) at this receiver:
\[
 (\sigma A)_i=B_p-\lambda H_p
   =(\beta A)_i-\lambda(hA)_i-(r_t-\lambda)H_t-(r_u-\lambda)H_u .
\]
Substitute (6),(7). There are a constant \(\chi\) and a polynomial \(H\in\mathcal P_2\), independent of the receiver, for which
\[
             (\sigma A)_i=\beta_i P(x)+h_i H(x),\qquad
             P(X)=X/2-\chi J_T(X)                              \tag{8}
\]
through the entire measured prefix. In particular \(P(0)=0\). Formula (8) is computed on the full original strict matrix, including every skipped copy and every silent host peer. We have made no grade claim about \(\sigma A\).

## 3. Four common roots, but inconsistent host derivatives

Suppose that the actual \(\sigma A\) belonged to \(W\). Then for some \(D\in\mathcal P_3\) and scalar \(\rho\),
\[
                          \sigma A=hD(Y)+\rho\sigma .
\]
On the two original independent host pairs, comparing (5),(8) with this identity gives
\[
                      \rho=P(p),\qquad D(p)-H(p)=\lambda P(p).   \tag{9}
\]
At an active nonhost measured label \(x\in\{t,u,a,b_*\}\) it gives \(D(x)-H(x)=r_xP(x)\). From \(TA=0\) and (1) one also has \(S_3(x)=-r_x J_T(x)\).

Define two real degree-at-most-four polynomials
\[
\begin{aligned}
 B_0(X)&=(X-p)S_3(X)-4Q(X)(X/3-p/2),\\
 R_1(X)&=(X-p)\big[D(X)-H(X)-\chi S_3(X)\big]+2Q(X).
\end{aligned}
\]
At each of the four distinct measured nonhost labels of nonzero clock, \(B_0=0\) follows from \(S_3(x)=-r_x J_T(x)\) and the ratio calibration; \(R_1=0\) follows from
\[
                    D(x)-H(x)-\chi S_3(x)=r_x x/2 .
\]
If \(u=0\), the calibrated ratio is zero, \(Q(0)=0\) by (2), and the actual two equations read \(S_3(0)=0,\ D(0)-H(0)=0\) since \(P(0)=0,\ \beta=0\). Both polynomials have this fourth root also in that case. Thus \(B_0,R_1\) are scalar multiples of the same monic product of the four distinct roots. This remains true if either polynomial were zero.

At the host \(p\), formulas (5),(9) give
\[
\begin{aligned}
 B_0(p)&=2pQ(p)/3, & B_0'(p)&=\lambda p^2/6+2pQ'(p)/3-4Q(p)/3,\\
 R_1(p)&=2Q(p),    & R_1'(p)&=\lambda p/2+2Q'(p).
\end{aligned}
\]
For the last formula use \(P(p)=p/2+\chi p^2/6\), so the \(\chi\)-terms cancel by \(S_3(p)=\lambda p^2/6\). Consequently
\[
           R_1'(p)B_0(p)-R_1(p)B_0'(p)=\frac83 Q(p)^2\ne0 .
\]
This contradicts their proportionality by the four common roots. No division by an ordinary score at \(u=0\), by \(\lambda\), by \(\chi\), or by a polynomial leading coefficient is used. Every divided factor was independently paid: \(p,t,\Delta,p-t,p-u,t-u\) are nonzero by the inlet, each ratio read is on an actual nonzero \(h\)-coordinate, and nonzero nonhost \(x\) is required before its ratio formula is used. We conclude \(\sigma A\notin W\), as asserted.

## 4. Ranks on the original tableau

The numerical spread \(E_6+CE_6\) has dimension 15 and annihilator \(K+h\mathcal P_2(Y)\), by first overflowing degree and the six effective dual labels. If the actual \(E_7\) were that 15-dimensional spread, \(\sigma\in K\) would annihilate it, hence \(\sigma A\) would annihilate \(E_6\) by \(AE_6\subset E_7\). The proved obstruction rules this out. The actual \(L_4\) bounds \(\dim E_7\le16\), so
\[
                         \operatorname{Ann}E_7=h\mathcal P_2(Y).
\]
Clock-marking once and comparing with the genuine \(L_3\) gives \(\operatorname{Ann}E_8=h\mathcal P_1(Y)\); marking once more and comparing with the genuine \(L_2\) gives \(\operatorname{Ann}E_9=\mathbb Rh\). The degrees decrease exactly by one because there are at least six distinct active labels.

Finally \(hA\notin\mathbb Rh\): at the first active \(t\), \(hA=0\) by strictness and \(h_t\ne0\); at the first active \(u\), every nonzero prior \(\beta,h\) read is at \(t\) with ratio \(r_t=-1/t\). Equation (6) implies
\[
                            (hA)_u/h_u=-t(r_u u+1)/2
                                      =p(u-t)/\Delta\ne0 .
\]
This includes \(u=0\). Thus \(E_{10}\) cannot stay \(E_9=\ker h\), since \(AE_9\subset E_{10}\) would force \(hA\in\mathbb Rh\). It is full. The [original scalar alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) gives the corresponding pure ranks \(f_j=\dim E_j-13+j\) for \(j=7,\ldots,10\). All ranks are actual. No assertion about a fourth-adjoint rank of four is made.

The accompanying replay checks the new scalar relations with exact characteristic-zero symbolic arithmetic, verifies pinned input receipts, and checks the degenerate original unit case separately. This is a written argument, not a new native Lean theorem.
