# Order twelve is impossible with three off-old nonterminal raw clocks

In the original F15 decoder architecture, suppose that the last four strict rows have distinct clocks \(a,b,c,1\), **all four off the nine old evaluation labels**. Even with an independently movable third raw clock and a free degree-twelve scalar quadrature error, the actual order-twelve conditions contradict the old chronology. The proof covers signed and zero old weights, exterior clocks, and zero or nonzero raw taps. It does not cover zero individual raw output weights, repeated clocks, different source spans or arbitrary nineteen-stage methods.

## 1. Original attachment and required ranks

Use the same old F11 source frame and its four later strict evaluations \(h,e,z,w\), in that physical order. The old monic nodal polynomial is \(K_9=K_5(X-h)(X-e)(X-z)(X-w)\), with nine distinct labels, one of the initial five equal to \(0\), and none equal to \(1\). Only the evaluated old rows may have nonzero old weights. The original strict raw block is \(N\) and its individual output weights \(\lambda_i\) are all nonzero. With the continuous integral \(I\) on \([0,1]\), let \(I_X F=\int_0^X F\), and let \(\widehat I\) be the actual pooled scalar rule. Its degree-eleven exactness follows from the ordinary bushes. Do not assume \(\epsilon_{12}=\widehat I(X^{12})-1/13=0\).

The precise source hypotheses are these.

* For an original rooted input \(t\), let \(p_t\) be its degree-at-most-eight interpolation on the nine true old evaluations, and let \(f_t\) be its actual raw profile minus \(p_t\) evaluated at \(a,b,c\). The actual old unary is the polynomial \(\operatorname{rem}_{K_9} I_Xp_t-L_t\) on the nine evaluated sites. The correction \(L_t\) uses two actual lower columns and the four high columns \(L_i\) from \(K_5X^i\), \(0\le i\le3\). Their degree is at most eight. On any high source \(F\in K_5\mathbb R[X]_{\le3}\) the correction is \(\operatorname{rem}_{K_9} I_XF\) minus the actual earlier old taps \(F(q)C_s\) with \(q\) strictly before \(s\) in \(h,e,z,w\), each multiplied by the corresponding physical coefficient. Here \(C_s\) is the old cardinal at \(s\). In particular the only \(z\)-to-\(w\) correction coefficient is the literal \(A_{w,z}\). The two leading source coefficients of degree eight and seven come from \(p_t\) itself; the lower decoder has degree at most five.
* The raw old part is the actual old primitive minus \(N\) times earlier raw old evaluations, with each of the six true source contrasts corrected by \(V_i(L)-L(c_i)\), where \(V_i(L)=I(\kappa_iL)/\lambda_i\) for the four literal degree-three raw cardinals \(\kappa_i\). Thus with \(C=\operatorname{diag}(a,b,c)\) and \(K=K_9|_{a,b,c}\), on the nonterminal slots
  \[
                       f_{[t]}=V(L_t)+N f_t+[X^8]p_t\,K/9 .
  \]
  The same leaf operation on the root gives \(f_{t+\mathrm{leaf}}=C f_t+[X^8]p_t K\), by the actual division of \(Xp_t\) by \(K_9\).
* The true evaluations through size six are truthful; their size-six source contrasts span the two lower columns with no high contribution. Actual safe inputs through size seven (all child sizes at most five) have the high span \(K_5\mathbb R[X]_{\le1}\) after lower subtraction. The true size-eight and size-nine bushes have the next unit \(L_2,L_3\) coefficients, respectively, and zero input discrepancy. At least one actual mixed size-seven input has \(p_{t,8}=[X^8]p_t\ne0\).

None of the remaining ranks or zero taps used below is presumed. In particular there is no stipulated affine second adjoint, no required nonzero old weight or nonterminal tap, and initially no relationship between the effective mark clock and the actual old \(w\).

Write \(T=1-X\). The actual covectors \(d_j=\lambda T^j N-\lambda T^{j+1}/(j+1)\) can be restricted to the three nonterminal slots for \(j\ge1\), since the last clock is \(1\). Put \(\eta=d_1,\rho=d_2\). The order-twelve rooted covariance is the true \(T^j\) root mark on \([t]\) minus \(T^{j+1}/(j+1)\) on \(t\), of maximum size \(|t|+j+1\). The continuous primitive satisfies this relation; the actual row formula with cardinal interpolation gives
\[
 \eta f_t=0\quad(|t|\le10),\qquad
 \rho f_t=0\quad(|t|\le9),\qquad
 d_3 f_t-\frac{13}{36}\epsilon_{12}p_{t,8}=0\quad(|t|\le8).
 \tag{1}
\]
In fact the \(K_9/9\) terms from old remaindering and the raw unary cancel in the full weighted expression, since only raw coordinates can see \(K_9\). The correction terms cancel for \(j\le3\) by \(I(T^j L_t)=\widehat I(T^jL_t)=\lambda T^j V(L_t)\). In the primitive part only \(j=3\) can have degree twelve, with leading difference \(-p_{t,8}(1/9+1/4)\). This establishes the sign of the only scalar error in (1).

## 2. The genuine first marks determine the effective mark and mixed unary

The size-ten bush gives \(\eta K=0\), while \(\eta_c=-\lambda_c(1-c)^2/2\ne0\) by strictness. All three entries of \(K\) are nonzero. On a true input, the first two added-leaf identities give
\[
 \eta f_{t+\mathrm{leaf}}=\eta C f_t,\qquad
 \eta f_{t+2\,\mathrm{leaves}}=\eta C^2 f_t+p_{t,8}\eta CK.
\]
If \(\eta\) has only two live entries, \(\eta CK\ne0\) by the two-clock determinant, while the first two reads kill both these entries of \(f_t\) through nine; the second-mark equation contradicts a live \(p_{t,8}\) at size seven. A singleton is impossible by \(\eta K=0\). Thus all three entries are live. If \(\eta CK=0\), the three Vandermonde marks would give \(f_t=0\) through eight, again contradicting the leaf mark of the mixed size-seven tree. Consequently the line \(\ker(\eta,\eta C)\) has a unique vector \(v\) with \(\eta C^2v=\eta CK\), and its three entries are nonzero. This gives
\[
 f_t\in\mathbb R v\ (|t|\le9),\quad f_t=-p_{t,8}v\ (|t|\le8),\qquad
 (C-\gamma)v=K
 \tag{2}
\]
for a real \(\gamma\) distinct from \(a,b,c\): \(Cv-K\) lies on the same line. The actual third added-leaf comparison on a size-seven input is
\[
 0=\eta C^3 f_t+p_{t,8}\eta C^2K+
             (p_{t,7}-[X^8]K_9\,p_{t,8})\eta CK .
\]
Substituting (2) gives \(p_{t,7}=([X^8]K_9+\gamma)p_{t,8}\). All tree sizes used here are within (1).

The true lower inputs and safe bushes through size nine, followed by their actual unaries, give \(\eta V=0\) on all six columns. For the size-nine bush the added \(K/9\) is killed by \(\eta\). The mixed unary now gives \(\eta Nv=0\); strictness at \(a\), with \(v_a\ne0\), yields \(Nv=\tau(C-a)v\) for a real \(\tau\) possibly zero. The unaries of the true lower and first two high inputs, using the full normalization through eight from (2), give \(V(L)=[X^8]L\,v\) on the lower plane and \(L_0,L_1\). The actual size-eight bush unary yields \(V(L_2)\in\mathbb Rv\) from its true size-nine discrepancy.

Set \(R=(X-h)K_5,\ P=(X-e)R,\ P_\star=(X-z)P=K_9/(X-w)\). The high correction on \(P\) is \(L_P=I_XP-\delta C_w\), where \(\delta=A_{w,z}P(z)\) and \(P(z)\ne0\). Write \(V(L_P)=\ell v\) and \(\xi=\ell+\delta[X^8]C_w\). The two leading coefficients of a true mixed size-seven source agree, after division by \(p_{t,8}\ne0\), with
\[
                 F_\gamma=P_\star+(\gamma-w)P .
\]
Its actual correction is \(L(F_\gamma)=\operatorname{rem}_{K_9} I_XF_\gamma-(\gamma-w)\delta C_w\). Subtract the lower and first two high columns on this actual input and compare its fully normalized unary at size eight. The result is
\[
 \begin{split}
 V(L(F_\gamma))&=Nv-K/9-(\gamma-w)\delta[X^8]C_w\,v,\\
 V(I_XP_\star-K_9/9)&=Nv-K/9-(\gamma-w)\xi v .
 \end{split}                                                       \tag{3}
\]
For the first line, the top coefficient of \(\operatorname{rem}_{K_9} I_Xp_t\) divides by the same \(p_{t,8}\) to give \([X^8]\operatorname{rem}_{K_9} I_XF_\gamma\). The actual correction differs from it by the displayed cardinal. The second line follows by removing \((\gamma-w)L_P\).

## 3. Original reflected moment equations

Let \(U_j=\sum_{i=a,b,c}\lambda_i(1-c_i)^j v_i\), \(S_s=1-s\), and \(M_j=\widehat I(T^jP)\). Then \((U_1,U_2,U_3)\ne(0,0,0)\) by the invertible three-slot Vandermonde. From the live mixed input in (1),
\[
 \lambda T^j Nv=\frac{U_{j+1}}{j+1}
                      -{\boldsymbol 1}_{j=3}\,\frac{13}{36}\epsilon_{12},
                      \qquad j=1,2,3 .
\]
Taking those three actual reflected reads of (3) and using the continuous Fubini kernel \(T^{j+1}/(j+1)\) gives
\[
       \widehat I(T^{j+1}P_\star)
          =U_{j+1}+(j+1)(w-\gamma)\xi U_j,\qquad j=1,2,3 .
 \tag{4}
\]
At \(j=3\), replacing \(I(T^4P_\star)/4-I(T^3K_9)/9\) by its discrete form introduces \(-\epsilon_{12}/4-\epsilon_{12}/9\), the same error as on the raw right side. Thus (4) does not assume a degree-twelve exact scalar rule.

First suppose \(\gamma\ne w\). Define
\[
 D_j=\frac{\widehat I(T^jP_\star)-U_j}{w-\gamma},\qquad
 \beta=\delta[X^8]C_w(w-\gamma).
\]
The root identities and actual \(K_9\) read give the following undivided recurrences and comparisons:
\[
 \begin{aligned}
 S_wD_j-D_{j+1}&=U_j &&(j\ge1),\\
 D_{j+1}&=(j+1)\xi U_j &&(j=1,2,3),\\
 \frac{M_{j+1}}{j+1}&=\xi U_j+\beta D_j &&(j=1,2,3).
 \end{aligned}                                                     \tag{5}
\]
For the first, use \(K_9=(X-w)P_\star\) and \(\widehat I(T^j K_9)=(1-\gamma)U_j-U_{j+1}\) at all those degrees: only raw nodes can see \(K_9\), and \((C-\gamma)v=K\). For the third, take \(T^j\) on \(V(I_XP-\delta C_w)=\ell v\); \(T^{j+1}P\) has degree at most eleven. The first two lines give
\[
 (1+3\xi)U_2=2\xi S_w U_1,\qquad
 (1+4\xi)U_3=3\xi S_w U_2 .                                       \tag{6}
\]
Using \(P_\star=(X-z)P\) in degrees \(j=2,3\) and the full (5), the two original comparisons become, before division,
\[
           (\gamma-z-(j+1)\beta)D_j+jS_z\beta D_{j-1}=0,
                  \qquad j=2,3 .                                  \tag{7}
\]
These are necessary equations on actual weighted moments.

We will also use two literal consequences of the original fourth comparison. For \(j=4\) on \(|t|\le7\) the actual expression is
\[
 d_4 f_t+\lambda T^4V(L_t)-\widehat I(T^4L_t)
     +\widehat I(T^4 I_Xp_t)-\widehat I(T^5p_t)/5 .
 \tag{8}
\]
On the lower and first two high safe sources the last difference is zero (degrees at most eleven and continuous Fubini), and \(f_t=0\). Thus the normalization on these columns also holds for the reflected **scalar** fourth read: \(\widehat I(T^4 L)=[X^8]L\,U_4\). On a true mixed size-seven input, remove those already-paid columns and divide by its live \(p_{t,8}\). The difference in the primitive part can be evaluated on \(F_\gamma\), since only its two top coefficients can contribute an error. Substituting the first line of (3) into (8) now cancels the \(Nv,K\) terms and gives
\[
 0=(U_5-\widehat I(T^5 F_\gamma))/5
                 +(\gamma-w)\delta(\widehat I(T^4 C_w)-[X^8]C_w\,U_4).
 \tag{9}
\]
In particular for \(\gamma\ne w,\delta=0\), (9) gives \(M_5=D_5\) directly. Equation (9) is a genuine mixed grade-seven read, not a size-eight fourth condition.

For an old label \(s\), put \(P_s=K_9/(X-s)\) and \(D_{s,j}=\widehat I(T^j P_s)-U_j\), without dividing by its old mass or \(s-\gamma\). Its exact recurrence is
\[
                S_s D_{s,j}-D_{s,j+1}=(s-\gamma)U_j .
 \tag{10}
\]
In particular \(D_{w,j}=(w-\gamma)D_j\). Write \(r_j=\widehat I(T^jR),\,k_j=I(T^j K_5)\). The actual strict high corrections on \(R\) and \(K_5\) imply
\[
 \begin{aligned}
 (r_{j+1}/(j+1))_{j=1}^{q}
       &\in\operatorname{span}\{(D_{z,j})_{j=1}^{q},(D_{w,j})_{j=1}^{q}\},\\
 (k_{j+1}/(j+1))_{j=1}^{q}
       &\in\operatorname{span}\{(D_{e,j})_{j=1}^{q},(D_{z,j})_{j=1}^{q},
                                                   (D_{w,j})_{j=1}^{q}\},
                     \qquad q=3,4 .
 \end{aligned}                                                     \tag{11}
\]
Indeed \(R\) kills the \(h\) donor and can only use \(C_z,C_w\); on \(K_5\) one may also use \(C_e\). Each receiving column, after subtracting its top coefficient times \(v\), contributes a multiple of the corresponding \(D_s\). For \(q=3\) the actual raw actuation/cardinal exactness gives these compensated moment equations, and for \(q=4\) the safe comparison in (8) supplies the extra entry. The primitives on the left have degrees at most seven, hence all the stated continuous Fubini evaluations equal their scalar sums (including \(r_{q+1}\)). These span statements make no full-rank assumption on any of the three receiving columns.

## 4. The regular case forces a dark old terminal, even without shared clocks

If \(\gamma\ne w,\xi U_1 U_2\ne0\), then \(D_2,D_3\ne0\). The exact ratios from (5)–(6) are
\[
       \frac{2D_1}{D_2}=\frac{1+2\xi}{S_w\xi},\qquad
       \frac{3D_2}{D_3}=\frac{1+3\xi}{S_w\xi}.
\]
Dividing (7) by the two live \(D_j\) and subtracting gives \(\beta(S_z/S_w-1)=0\). Therefore \(\beta=0,\gamma=z,\delta=0\). Since \([X^8]C_w\) and \(P(z)\) are nonzero, the actual edge \(A_{w,z}\) vanishes. With \(P_z=(X-w)P=P_\star+(z-w)P\), (5) gives
\(\widehat I(T^2P_z)=U_2+(w-z)D_2+(z-w)M_2=U_2\). At the three raw nodes \(P_z=v\) by \(\gamma=z\), and among old nodes only \(z\) can see it. Thus its old mass is zero. Exact degree-eleven integration of each \(\kappa_iP_z\) then gives \(V(P_z)=v\), since \(\kappa_i(1)=0\) for the nonterminal cardinals. The physical rows \(z,w\) can be swapped: their mutual taps are both zero, so the actual tableau remains strict after the corresponding row/column/weight permutation. The new last old row is \(z\), and \(F_\gamma=P_z\) now has no tap from its three predecessors. By (3) its correction has \(V(I_XP_z-K_9/9)=Nv-K/9\).

If instead \(\gamma=w\), (4) gives \(\widehat I(T^2P_\star)=U_2\) without any division. At the raw clocks \(P_\star=v\), so the same sole old atom argument gives zero old mass at \(w\) and hence \(V(P_\star)=v\). The same exact primitive identity follows from (3). No physical permutation is needed.

For clarity, the reused dark-chronology argument below is a statement about moments, not an application of the hypotheses of a shared-raw-clock theorem. In either case let \(u_\star\) be the last old clock after the permitted permutation, \(u\) the preceding one, and set \(P_{\rm dark}=K_9/(X-u_\star)=(X-u)P\). Define \(m_i(Q)=I(T X^iQ)\). The two normalized lower high columns and the third line condition give exactly
\[
 \begin{split}
 {\bf m}(I_XK_5)&\in\operatorname{span}\{{\bf m}(R),{\bf m}(XR)\},\\
 {\bf m}(I_XR)&=\zeta\,{\bf m}(P),\\
 {\bf m}(I_XP)&=\omega\,{\bf m}(P_{\rm dark}),
 \end{split}
\]
where \({\bf m}=(m_i)_{i=0}^2\). After normalization, the last cardinal disappears, the penultimate becomes proportional to \(P\), and the \(e\) cardinal becomes proportional to \((X-u)R\). The asserted spans therefore follow from the actual strict order, including after the swap. No read uses a later donor. The last two exact reflection identities are
\[
   m_i(I_XP_{\rm dark})=\tau(m_{i+1}(P_{\rm dark})-a m_i(P_{\rm dark})),
                         \qquad i=0,1 ,
\]
from \(V(I_XP_{\rm dark}-K_9/9)=Nv-K/9\) and degree-\((10+i)\) scalar exactness on the \(K_9\) term. The vector \({\bf m}(P_{\rm dark})\ne0\) since \(v\ne0\) and the actuator Vandermonde is invertible. These are exactly the scalar identities (1) and (2) in Sections 2–4 of the [dark chronology proof](../erk12-f15-three-live-dark-chronology-cap), with \(u\) in place of that proof's penultimate \(z\). Their collision proof depends only on these identities and actual distinctness, including \(a\ne u\) and \(h,e,u,u_\star\ne1\); it never uses a shared raw last clock after the identities have been earned. At its \(\zeta=0\) leaf when \(\tau=0\), use the independent positive \(T^2X\) integral in Section 3 of the [zero-tap proof](../erk12-f15-three-live-zero-raw-tap-cap), which uses the same three moment equations. Thus these two dark cases are excluded for arbitrary \(\tau\), including zero.

## 5. All zero-moment exits

Continue with \(\gamma\ne w\). The only remaining cases of (6) have \(\xi U_1U_2=0\). If \(\xi\ne0,\ U_1=0,\ U_2\ne0\), (6) gives \(\xi=-1/3\) and \(U_3=3S_w U_2\). The true \(Nv=\tau(C-a)v\) and its first two paid moments give
\[
  \tau(1-a)U_1=(\tau+1/2)U_2,\qquad
  \tau(1-a)U_2=(\tau+1/3)U_3.
\]
Hence \(\tau=-1/2,\ U_3=3(1-a)U_2\), forcing forbidden \(a=w\). If \(\xi\ne0,\ U_2=0\), the first equation of (6) gives \(U_1=0\), then \(U_3\ne0\) and \(\xi=-1/4\). The remaining \(\xi=0\) case gives \(U_2=U_3=0,\ U_1\ne0\).

* **\(\xi=0\).** Equations (5) give \(D_2=D_3=D_4=0,\ D_1=U_1/S_w\ne0\). Equation (7) at \(j=2\) gives \(\beta=0\) and hence \(\delta=0\). Thus \(M_2=M_3=M_4=0\), and \(M_5=D_5=-U_4\) by (9) and (5). From \(P=(X-e)R\), \(r_3=S_e r_2,\ r_4=S_e^2r_2,\ r_5=S_e^3r_2\). The last three entries in the first span of (11) for \(q=4\) must be a geometric progression: the \(w\) column vanishes there and (10) makes the \(z\) tail proportional to \((1,S_z,S_z^2)\), including zero. If \(r_2\ne0\), their successive ratios \(3S_e/4,4S_e/5\) are unequal. Thus \(r_2,\ldots,r_5=0\), and \(M_5=S_e r_5-r_6\) gives \(r_6=U_4\) using the **actual scalar** sixth moment. No equality of \(r_6\) with its continuous integral is required. Now \(P_z=(X-w)P\) and \(P_e=(X-z)(X-w)R\) give \(D_{z,j}=D_{e,j}=0\) for \(j=2,3,4\) by these exact moments. All three new receiving columns vanish in those entries. The second span of (11) therefore gives \(k_3=0\), and \(r_j=S_h k_j-k_{j+1}=0\) for \(j=2,3,4,5\) gives \(k_2,\ldots,k_6=0\). Since \(K_5/X\) is a real monic quartic, this contradicts \(I(T^2X(K_5/X)^2)>0\).
* **\(\xi=-1/4,\ U_1=U_2=0,\ U_3\ne0\).** We have \(D_1=D_2=D_3=0,\ D_4=-U_3\), hence \(M_2=M_3=0,\ M_4=-U_3\) even if the true \(z\)-to-\(w\) tap is nonzero. Also \(\widehat I(TP_\star)=0\) gives \(M_1=0\). The first three entries in the first span of (11) are geometric by (10), since \(w\) vanishes there and \(U_1=U_2=0\). If \(r_2\ne0\), their successive ratios \(2S_e/3,3S_e/4\) differ, using \(M_2=M_3=0\). Thus \(r_2,r_3,r_4=0\), and \(M_1=0,\ M_4=-U_3\) give \(r_1=0,\ r_5=U_3\). Evaluating \(P_z,P_e\) as in the preceding case gives \(D_{z,j}=D_{e,j}=0\) for \(j=1,2,3\). The second span of (11) now gives \(k_2=0\), then \(k_1,\ldots,k_5=0\) from \(r_1,\ldots,r_4=0\). This contradicts \(I(TX(K_5/X)^2)>0\).

In both contradictions the weight that matters is the continuous positive weight on \((0,1)\), not any positivity assumption about the discrete rule. The preliminary conditions on \(\xi,U_1,U_2\) exhaust the real cases, including the possible zero scalar weights and singular compensated cardinal ranks.

## Replay

Python 3 and SymPy; no compiled artifacts. The symbolic replay checks the uncancelled old receiver identity, both short singular moment computations, the mixed fourth cancellation and the surviving dark-chronology recurrence. The separate Fraction replay reconstructs the moment/cardinal laws from different exact polynomials, checks the two continuous positive tests on signed/exterior sites, and verifies strict physical stage permutation and the literal rooted elementary weights under a zero edge. These are checks of the proof ingredients, not an assumed order-twelve tableau or a numerical nonexistence test.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B independent.py | cmp - independent.log
