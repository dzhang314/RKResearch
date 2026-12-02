# Original real DIRK14 M6 (2,2): three exterior inverse heads cannot precede the first shared return

**Result and scope.** No original real ordinary width-19 order-14 lower triangular RK tableau in the following chart has both literal raw16 and raw15 exterior to the common reverse clock: full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), \((k,z)=(2,2)\), live numerical \(q,bw\) pools, \(f_5=4,\ F_4=U_f\), exactly thirteen actual head labels, and the actual \(d,e\) at the second nonzero forward core clock \(\theta\) with four distinct varying-\(u\) profiles and \(h=0\) there. We prove the newly excluded case of **two actual exterior rows immediately after the first retained shared raw14**, including the \(i=10\) nonzero-tap case and either possible terminal-repeat placement. We then combine that case with the prior exterior raw14 exclusion and the two true late eigenline quotients. There is no update to the unrestricted stage bound.

## 1. The physical retained prefix and the exact grade caps

Use the [fourth inverse contact](../dirk14-m6-two-two-live-bw-common-clock-silent-fourth-inverse-contact/README.md), the [exterior raw14 exclusion](../dirk14-m6-two-two-live-bw-common-clock-silent-fourth-exterior-exclusion/README.md), and the [exterior raw13 terminal-repeat exclusion](../dirk14-m6-two-two-live-bw-common-clock-silent-raw13-terminal-repeat-exclusion/README.md). In actual inverse order raw19 is the literal terminal with inverse clock zero, raw18 is the first actual \(d\)-pivot, and raw17, raw16, raw15 are three actual exterior heads. The exterior raw14 exclusion puts raw14 at \(\theta\). For now assume raw13 and raw12 are both exterior, so the retained causal prefix through raw12 is exactly
\[
  (\text{raw19},\text{raw17},\text{raw16},\text{raw15},\text{raw14},\text{raw13},\text{raw12})
   \quad\text{with clocks}\quad (0,a,b,c,s,x,y).
\]
Here \(a,b,c,s,x\) are distinct nonzero, and \(y\notin\{a,b,c,s,x\}\) but **may be zero**. In fact we can normalize \(c=1\) by dividing the original inverse clock and reverse matrix by the same nonzero actual raw15 inverse clock. All primitive payments respect this normalization because \(\int_0^t p(v/\gamma)\,dv=\gamma (Jp)(t/\gamma)\), where \(Jp(X)=\int_0^X p\). In the rest of the proof the normalized letters are used, including \(c=1\).

Perform only the causal \(d\)-pivot compensation at physical raw18. Write \(L\) for the resulting normalized lower triangular matrix, \(\beta=\pi b\) for the compensated ordinary vector, \(r'=\pi r\) for the actual head, and \(e'=\pi[d(u-u_{18})]\) for the independent localized covector. In particular \(e'_s=d_{14}(u_{14}-u_{18})\ne0\). It is zero at the literal terminal and all exterior outputs. At raw14 both \(\beta_s,r'_s\ne0\) by the actual compensation and the true intercept on \(\theta\); every indicated exterior has both entries nonzero. These are the ordinary/head guards of the cited physical prefix proofs. If \(y=0\), the **separate actual** preterminal row raw12 has \(\beta_y\ne0\) and a nonzero head by the unmasked terminal equation. The literal terminal still has \(r'=0\). No operation identifies, replaces or interchanges those two physical rows. Distinct exterior labels follow from the full exterior local trace and the fixed actual \(W\) at each nonzero forward clock; if forward clock 0 is headed, it has at most one exterior head beside the literal pure origin. Thus allowing inverse zero at raw12 creates no other numerical coincidence in this prefix.

Let \(Y\) denote diagonal multiplication by the normalized inverse clock, let \(\mathcal P_j\) denote scalar polynomials of degree at most \(j\), and choose the actual \(k\ne0\) for the normalized fourth-degree primitive. Write \(\rho=r'/k\) and \(f_t=\rho_t/\beta_t\) at the indicated ordinary-live sites (indices on entries here denote physical rows). The \(\rho\)-head equals \(\beta\varphi\) on the first three exterior sites. The elementary reverse caps used here are:
\[
\begin{array}{c|c|c}
j & L(\beta F)-\beta JF\quad(\deg F\le j)
  & L(\rho K)\quad(\deg K\le j-4)\\ \hline
4 & \rho\mathcal P_1 & \rho\mathcal P_1\\
5 & \mathbb R e'+\rho\mathcal P_2 & \mathbb R e'+\rho\mathcal P_2\\
6 & \mathbb R e'+\rho\mathcal P_3 & \mathbb R e'+\rho\mathcal P_3 .
\end{array}
\]
The first two rows are the actual degree-four/five payments in the cited inverse proofs. For the third use the true [terminal-zero \(M_7^0=U_r+q\mathcal P_3\)](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md): the original \(r\) can replace \(q\) modulo the clock-local \(U_r\), and the original degree-six ordinary primitive error is in \(M_7\) by the exact order-14 reverse Fubini pairing. It is terminal-zero by actual \(A e_{\mathrm{term}}=0,\ JF(0)=0\). Likewise \(r\mathcal P_2\subset M_6\) advances into \(M_7^0\); the omitted source is a multiple of \(d\) and its advance is in \(M_4\). The actual \(L e'\) also lies in \(\mathbb R e'+\rho\mathcal P_3\) by \(e\in M_6\). Multiplication by \(Y\) preserves the localized line \(\mathbb R e'\). We never erase that line by projection or charge a grade-seven scalar input.

## 2. A paid identity for the doubled advance

Put \(U=(X-a)(X-b)(X-c)\), \(p=XU\), \(\varphi=J[X(X-a)(X-b)]\), and \(\Psi=J\varphi\). We use the affine polynomial \(\ell\) with values \(\Psi/\varphi\) at \(a,b,c\). Its exact primitive identity is \(\Psi-\ell\varphi=\epsilon Xp\), with \(\epsilon=\ell(0)/(2c)\ne0\). At first shared \(s\), put \(A=(f_s-\varphi(s))/p(s)\). The true fourth contact gives
\[
    T_A(s)=0,\qquad
    T_A(X)=(1-A)\epsilon X-A(1-A)\ell(X)-A^2(X-c).
\]
This affine polynomial has its **only** root at \(s\). Specifically with \(c=1,\ \Sigma=a+b,\ ab=\Sigma^2/(6-\Sigma)\), its slope is \(-\Delta/[10(2\Sigma-3)]\), where \(\Delta=(4A+1)((3\Sigma-6)A+\Sigma)\), and
\[
  \Delta s=2A((9\Sigma-15)A+\Sigma),\qquad
  \Delta(s-1)=(A-1)(6A(\Sigma-1)+\Sigma).
\]
These are the [fourth-contact scalar identities and nonzero slope guards](../dirk14-m6-two-two-live-bw-common-clock-silent-raw12-terminal-repeat-exclusion/README.md) §3; that calculation used only the first three heads and the actual shared fourth contact, not the later raw11 or any repeat premise. In particular if \(\Delta=0\), the numerator forces \(A\ne0\) and \((9\Sigma-15)A+\Sigma=0\). Its combination with \(4A+1=0\) gives impossible \(\Sigma=3\), and with \((3\Sigma-6)A+\Sigma=0\) gives impossible \(3A(2\Sigma-3)=0\). The excluded \(\Sigma=3\) makes \(ab=3\) inconsistent with distinct real \(a,b\); \(2\Sigma-3\ne0\) follows from the true \(\varphi(c)\ne0\). In particular \(A\ne0,1\) because \(s\ne0,c\).

Write the actual retained inputs as
\[
       P=\beta p,\qquad H=\rho-\beta\varphi,\qquad G=H-AP.
\]
Both \(P,H\) vanish through \(a,b,c\); \(G\) vanishes through \(s\) as well. With ordinary expansion from the grade-four cap and calibration at the three exterior rows,
\[
          LP=\beta Jp-\rho(X-c-\ell),\qquad
          LH=-\beta\Psi+\rho\ell.                                    \tag{1}
\]
For the \(P\) multiplier use \(Jp=(X-c)\varphi-\Psi\). In particular the full multiplier in \(LP\) contains \(\ell\), not merely \(X-c\). For any nonzero extra physical head \(t\ne s\) among the subsequent exterior rows, if \(G_t=0\), (1) gives
\[
        (LG)_t=-\beta_t p(t)T_A(t)\ne0.                               \tag{2}
\]
For a genuinely repeated inverse-zero head at raw12, instead \(G_y=\rho_y\ne0\).

For a physical input \(v\) write \(\mathcal K v=[Y,L]v-L^2v\), where \([Y,L]=YL-LY\). For \(v=\beta F+\rho K\) with \(\deg F\le4,\deg K\le0\), the ordinary primitive parts of \([Y,L]v\) and \(L^2v\) each equal \(\beta J^2F\), by
\[
                         XJF-J[XF]=J^2F.
\]
Indeed \(YLv\) multiplies an ordinary primitive and a linear head by \(X\), \(L(Yv)\) has scalar input of degree at most five and a head of degree at most one, and the second application of \(L\) has the same cap. Thus \(\mathcal K P,\mathcal K H\) belong to \(\mathbb R e'+\rho\mathcal P_2\). Each vanishes at \(a,b,c\) by actual chronological zero input on those entire prefixes. Since \(\rho\ne0,\ e'=0\) there, the quadratic parts are identically zero. Thus \(\mathcal K P,\mathcal K H\in\mathbb R e'\). Also \(\mathcal K G=0\) **on the whole retained space**: its pure \(e'\) multiple has value zero at \(s\) by \(G=0\) through \(s\), and \(e'_s\ne0\). This deduction is from paid polynomial interpolation, not an assumption that \(L\) is exact integration or a numerical rank test at \(s\).

## 3. First exterior: physical diagonal zero, a nonzero tap, and its clock

Write \(\delta_t=L_{t,t}\) and use subscripts for physical rows. At first exterior \(x\) after \(s\), \(G_x\ne0\): otherwise \(G=0\) through \(x\), so \((LG)_x=0\) by causality, contradicting (2). The literal diagonal cancels in \(([Y,L]G)_x=0\) because all prior \(G\) operands vanish. But \((L^2G)_x=\delta_x^2G_x\), so \(\mathcal K G=0\) forces the **actual** \(\delta_x=0\). Therefore \(LG=0\) through \(x\).

At \(x\), the tap \(L_{x,s}\ne0\). Otherwise the inputs \(P,H\), which were zero through \(c\), both have zero advance at \(x\), since \(\delta_x=0\). Equation (1) would give \(\Psi(x)=f_x\ell(x)\) and then \((x-c)(f_x-\varphi(x))=0\). As \(x\ne c\), this contradicts \(\Psi-\ell\varphi=\epsilon Xp\) at \(x\). Now \(\mathcal K P=0\) at this **exterior** row, hence
\[
           (x-s)L_{x,s}P_s=(L^2P)_x=L_{x,s}\delta_s P_s.
\]
The product \(L_{x,s}P_s\ne0\), so \(x=s+\delta_s\). This intermediate exact condition uses no later location or signed moment. For comparison with the earlier scale parametrization, (1) and \(T_A(s)=0\) give \(\delta_s=-A(s-c)/(1-A)=A(6A(\Sigma-1)+\Sigma)/\Delta\), hence
\[
                       x=\frac{3A((8\Sigma-12)A+\Sigma)}{\Delta}.
\]
The proof below uses \(x=s+\delta_s\) directly, without testing six scale choices.

## 4. Second exterior: the genuinely paid cubic and the contradiction

Apply \(\mathcal K\) to the actual vector \(LG\). By (1), \(LG=\beta F+\rho K\) with \(\deg F\le5,\deg K\le1\). Both \([Y,L](LG)\) and \(L^2(LG)\) have the same scalar part \(\beta J^2F\) by the same primitive identity, now using the degree-six inputs \(YF,JF\) and head-degree-two inputs \(YK\) and the first advanced head. The remaining terms lie in \(\mathbb R e'+\rho\mathcal P_3\), including \(Le'\) in the double advance. Thus \(\mathcal K(LG)\) is in that true grade-seven terminal-zero cap. It is zero at the **four distinct exterior heads** \(a,b,c,x\) by the already proved entire-prefix vanishing of \(LG\) through \(x\). The four actual \(\rho\)'s are nonzero and all four local \(e'\) entries zero, so the interpolating cubic vanishes identically. Its sole possible \(e'\) multiple is zero at \(s\) by the same prefix argument and \(e'_s\ne0\). This earns
\[
                 [Y,L](LG)=L^3G
\]
on the whole retained space. No guessed grade-six other-bank vector or sixth-scale elimination is needed.

At \(y\), the left side vanishes by diagonal cancellation and \(LG=0\) through \(x\). The right side is \(\delta_y^2(LG)_y\); in particular \(\delta_y(LG)_y=0\), whether or not \(\delta_y\) is zero. By the already paid \(\mathcal K G=0\), this also gives
\[
     0=(L^2G)_y=([Y,L]G)_y=(y-x)L_{y,x}G_x .
\]
So \(L_{y,x}=0\), using only \(y\ne x\) and the actual \(G_x\ne0\). Consequently \((LG)_y=\delta_y G_y\). If \(\delta_y\ne0\), then \(G_y=(LG)_y=0\), which contradicts (2) for \(y\ne0\) or the literal nonzero \(\rho_y\) for a repeat \(y=0\). Hence \(\delta_y=0\). This argument never defines \(\alpha_y\) at a repeated terminal and never divides by \(\alpha_y-\alpha_x\) even when both are defined.

The remaining tap from \(s\) into \(y\) is **nonzero**: \(Le'\) belongs to \(\mathbb R e'+\rho\mathcal P_3\) and vanishes through \(c\) since \(e'\) first becomes nonzero at \(s\). Its cubic is therefore a multiple of \(U\). At \(x\), the only nonzero \(e'\) operand is at \(s\) and \(L_{x,s}e'_s\ne0\), so that multiple has nonzero coefficient. At \(y\), \(U(y),\rho_y\ne0\), even if \(y=0\), and again the only nonzero causal \(e'\) operand is at \(s\). This gives \(L_{y,s}\ne0\) without removing the original \(e'\)-axis. Using the paid \(\mathcal K P=0\) at exterior \(y\), and \(L_{y,x}=\delta_y=0\), we conclude
\[
         (y-s)L_{y,s}P_s=(L^2P)_y=L_{y,s}\delta_s P_s .
\]
Thus \(y=s+\delta_s=x\), violating literal exterior label distinction. This is uniform over all three \(i=10\) numerical-label forks: the raw12 repeat was handled at its true inverse zero, and raw11, repeated or not, is physically later than the proved contradiction. The older signed degree-six pair and common hull are not needed for the exclusion.

## 5. Dispatch and exact replay

When raw16 and raw15 are both exterior, the cited fourth-exterior theorem forces raw14 shared. The other varying shared raw is one of raw6 through raw13 (the two fixed other shared rows are raw3 and raw18). If it is raw12 or raw13, the [actual eigenline quotient theorem](../dirk14-m6-two-two-live-bw-common-clock-silent-eigenline-quotient-exclusion/README.md) gives a real order-14 width-18 tableau, already excluded by the unconditional width-19 floor. If it is at raw11 or earlier, raw13 and raw12 are both exterior to \(\theta\) and §§1–4 apply. This is the complete indicated three-exterior inverse-prefix case. A double earlier shared return at both raw16 and raw15 is separately excluded by that same public quotient theorem; the **single** earlier return families remain distinct. Other head counts, other reverse support geometries, or different gain/rank placements are not dispatched here.

Both standard-library modes pin the public prerequisites, independently verify the primitive and weighted cubic interpolations, check the actual chronological multiplication formulas on signed rational control rows, and keep the two physical inverse zeros distinct in both repeat positions. The mathematical operator/flag argument above is the exclusion; the controls are not random testing of tableaux. No Lean run or remote write was used.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh
bash replay.sh direct
~~~
