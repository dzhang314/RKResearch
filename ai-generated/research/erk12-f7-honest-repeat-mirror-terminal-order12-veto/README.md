# The alternate mirror-terminal order of the honest-repeat family

Normalization of the signed pair: formulas below use rough scores \(+1,-1\). More generally, for scores \(+s_0,-s_0\) with \(s_0\ne0\), use the weighted mirror difference \(d=s_0(\mathbf v_m-\mathbf v_r)\), replace the literal mirror covector by \(\nu=s_0\nu_{\rm literal}\), and divide each literal transmitting tap by \(s_0\). All subsequent uses of mirror differences and taps refer to these normalized quantities. The identities and row counts are unchanged.

This note completes the remaining physical order in `erk12-f7-terminal-honest-repeat-20261204.md`. It uses the same fixed dense-four F7 head, one signed zero-pool rough mirror at \(a\), honest first contact at \(b\), and exactly one distinct honest nonendpoint label \(u\) repeated among ten honest physical raw rows. All ordinary pools and honest scores are live. The mirror and both repeat members may occupy arbitrary positions, with the mirror after the first rough row and any compensated difference taps confined to later rows. The trial using terminal \(u^+\) is covered by the companion. **The whole such single-rough-pair, honest-double layout is excluded at real order twelve**, including mirror terminal. No global width bound changes.

We use the notation of the companion: \(d\) is the full mirror difference, \(\Delta\) the full honest-repeat difference, \(\delta=e_{u^+}^{\mathsf T}-e_{u^-}^{\mathsf T}\) its physical base contrast, \(\Omega_j\) the marked transmitting tap sums, \(D_j=Q_j-\lambda^\mathsf T T^{j+1}/(j+1)\), \(N=\nu B\). The signed rough pair supplies the true size-six vector \(\mathbf R\). Its true mixed product gives \(\nu_r=0\). Thus \(A\mathbf R\) has raw base \(l=B e_r\), zero mirror difference, and nonzero first honest contact. Every mark through degree five of \(l\) against the ordinary scores vanishes: these are the exact pure \(d_j^{\mathrm{RK}}\) tests on \(\mathbf R\), \(0\le j\le5\).

We repeatedly use the following endpoint-free sign test. If \(l\) agrees on the honest double and its group values at the nine distinct labels are \(K(T_i)p(T_i)\) with \(p\in P_4\), the exact pure moments and scalar degree ten imply \(\int_0^1 Kp^2=0\), impossible at the first contact. Thus four independent marked cubic cofactors cannot all annihilate \(l\) whenever \(\Delta(l)=0\).

## 1. The possible terminal row orders

Short profiles through eleven and the real \(\mathbf R\) force \(D_0+\nu=\tau\delta\) for some scalar \(\tau\). Short profiles have zero mirror difference. Thus
\[
            \tau\Delta+(\Omega_0+a)d=0
               \qquad\text{on all actual profiles through eleven}.
\]
If \(\tau=0\), the physical identity \(D_0=-\nu\) forces the mirror terminal: a last honest row after the mirror would have \(\nu_j=0\) by causality but \(D_0(j)=-\lambda_jT_j\ne0\). No transmitting taps are then possible. This case is treated in section 3.

If \(\tau\ne0\), put \(\kappa=-(\Omega_0+a)/\tau\), so \(\Delta=\kappa d\) through eleven. Put \(v_0=B_{u^+}-B_{u^-}\). Extension gives the actual input coupling
\[
      (v_0+\kappa\nu)z(\mathbf v)+(s_+-s_-)d(\mathbf v)=0
                      \quad\text{through grade ten}.
\]
Short \(EH_{10}\) leaves at most a constant cofactor on the nine label groups of the first row. Its rough coordinate is zero, and \(\Delta(A\mathbf R)=0\) from \(\nu_r=0\), hence \(\Delta(l)=0\). Its original tests on \(A\mathbf R\) with zero through three marks would give all four cubic cofactors on \(l\) if that constant were nonzero. The sign test eliminates it. Thus the first row is a physical contrast. At \(u^+\) its coefficient is \(\kappa\nu_{u^+}\), since \(v_0\) has no causal coefficient on that late repeat coordinate. We have therefore proved the literal relation
\[
                   B_{u^+}-B_{u^-}
                    =-\kappa\nu+\kappa\nu_{u^+}\delta .
\]

Delete the late repeat only for an algebraic weighted receiving calculation, keeping the early honest representative with the pooled score. For the remaining original rows, merge the former late donor column into the early repeated donor column, which preserves causality. Denote the restricted and merged clock rows by \(\widehat B\), the pooled scores by \(\lambda'\), and their moment rows by \(Q_j'\). The displayed row relation gives
\[
              \overline {Q_j}=Q'_j-\lambda_+\kappa u^j\bar\nu .
\]
Bars mean grouping at the repeated label, not deletion of any actual stage profile. From \(D_0+\nu\) pure contrast it follows that \(Q'_0=\lambda'^\mathsf T T-\alpha\bar\nu\), \(\alpha=1-\lambda_+\kappa\). At the last of these nine honest representatives \(v\), this forces \(\alpha\bar\nu_v=\lambda'_v v\ne0\). Thus at least one physical donor of that group precedes the mirror, so the mirror is after \(v\). If the mirror is not terminal, the only subsequent honest row is \(u^+\), the companion's terminal-repeat case. Otherwise the mirror is terminal. The displayed identity also forces \(\nu_j=0\) at every physical base donor after \(u^+\) when \(\kappa\ne0\). For the terminal mirror, \(\Omega_0=0\) and \(a\ne0\) indeed give \(\kappa\ne0\). Then the nonzero \(\bar\nu_v\) forces \(u^+\) to be the last honest row.

## 2. If the mirror is terminal and \(\tau\ne0\)

There are no physical transmitting taps. By the input coupling just proved, \(\kappa\nu_{u^+}\Delta=0\) through ten. If \(\nu_{u^+}\ne0\), this gives \(d=0\) through ten. For \(\nu_{u^+}=0\) one has \(\kappa=a/(\lambda_+u)\), because the terminal honest coordinate of \(D_0\) is \(-\lambda_+u\). The original \(d_1^{\mathrm{RK}}\) on shorts through ten shows its \(D_1+a\nu\) group to be a constant cofactor; its original tests on the marked \(l\) force that group zero by the sign test, as before. At last honest \(u^+\) the actual coefficient is \(-\lambda_+u^2/2\). Substitution of \(\Delta=\kappa d\) then gives \(a(a-u)d/2=0\) through ten, also making \(d=0\) there. The rough clock \(a\) cannot equal honest \(u\).

Thus \(\nu\) kills actual discrepancies through nine, and \(D_2\) does as well by the original \(d_2^{\mathrm{RK}}\). Their grouped affine cofactors must be dependent: if not, their first and second \(T\)-marks give all four cubic cofactors on \(l\), whose repeated values already agree. Therefore \(\bar D_2=\beta\bar\nu\). Folding the moment rows \(0,1,2\) now gives
\[
 Q'_0=\lambda'^\mathsf T T-\nu',\quad
 Q'_1=\lambda'^\mathsf T T^2/2-(v/2)\nu',\quad
 Q'_2=\lambda'^\mathsf T T^3/3-(v^2/3)\nu',\qquad \nu'=\alpha\bar\nu .
\]
Each marked proportion is fixed by its actual value at the last representative \(v\). The preceding distinct donor \(z\) has only the receiver \(v\); first two equations fix \(\nu'_z/\lambda'_z=2z-z^2/v\), and its literal second-degree residual is \(-z(z-v)^2/3\ne0\). This excludes the terminal mirror with \(\tau\ne0\).

## 3. If \(\tau=0\), mirror terminal and \(\bar\nu\ne0\)

Here \(D_0=-\nu\), no taps transmit, and \(d_0^{\mathrm{RK}}=a\,d\); thus \(d=0\) through eleven. It follows by extension that \(\nu\) kills actual discrepancies through ten, \(N,D_2\) through nine, and \(D_3\) through eight. Also \(D_1\) kills through ten. Their groups are respectively constant (\(\nu,D_1\)), affine (\(N,D_2\)), and quadratic (\(D_3\)) cofactors. All rough coordinates vanish. The group of \(\nu\) is a nonzero constant cofactor.

If \(\Delta(l)=0\), the four marks of \(\nu\) already give all cubic cofactors and the sign test fails. Thus \(\Delta(l)\ne0\). Any physical contrast annihilating \(l\) must now be literally zero. Comparing group cofactors and subtracting their matching combinations of \(\nu,T\nu,T^2\nu\) (all kill \(l\)) upgrades the conclusions to physical rows:
\[
 \quad D_1=-(v/2)\nu,\quad N=\eta(T-v)\nu,\quad
 D_2\in\operatorname{span}(\nu,T\nu),\quad
 D_3\in\operatorname{span}(\nu,T\nu,T^2\nu).
\]
Here \(v\) is the last honest clock and its physical coordinate \(\nu_v=\lambda_v v\ne0\) fixes the first two relations.

The familiar literal last-three contradiction for an interior terminal applies whenever the last three honest clocks are distinct, by the exact normalized residual \(2t(z-t)^2(t-1)/[3(z^2-z-2t)]\) of the companion `erk12-f7-zero-amplitude-canonical-transmitter-order12-veto-20261204.md`, section 3. When the two repeat copies occupy two of those slots, normalize the last honest clock to \(1\), and let \(z\) be the other clock among those slots:
- If both last slots are at the last clock \(1\), the literal first two columns force both normalized \(\nu/\lambda\) ratios to be \(1\). The two receivers can be aggregated for all earlier \(Q_j,N\).
- If the third-last repeats either \(z\) or \(1\), the exact \(N\) tail equation gives it the already known ratio at that clock, except when \(z=3,\ t=z\), or \(z=-1,\ t=1\), respectively. These are the two zero-denominator cases of \(z^2-z-2t\); the possible \(z=2\) was already ruled out by the nonzero penultimate \(N\) read. 
- At \(z=3,\ t=z\), let \(h=\nu_t/\lambda_t\). The literal third-degree defect at this earlier copy is \(9/4+11h/2\), while at its later partner \(h=-3\) the same-clock polynomial ratio \(D_3/\nu\) is \(19/4\). Thus \(9/4+11h/2=(19/4)h\), giving \(h=-3\). At \(z=-1,\ t=1\), the literal earlier defect is \(1/4-h/2\), whereas the last copy has ratio \(-1/4\), giving \(h=1\). These identities use \(D_3\) in the physical quadratic span, so they do not discard a split between same-clock receivers.

Now once the ratios of the two final same-clock receivers agree, aggregating their ordinary taps into each earlier donor also aggregates their \(N\) taps exactly. Take the last earlier honest donor at a third distinct clock. Its only later receiving labels are the two tail clocks. The same literal distinct-clock tail residual applies and is nonzero. Thus the nonzero grouped-\(\nu\) case is ruled out, including both resonances and negative clocks.

## 4. If \(\tau=0\), mirror terminal and \(\bar\nu=0\)

Now \(\nu=\lambda_+u\,\delta\) physically, and \(u^+\) must be the last honest donor (by \(D_0=-\nu\) and its last nonzero clock). The actual \(\nu\) vanishing through ten makes \(\Delta=0\) through ten, so \(v_0=B_+-B_-\) annihilates actual discrepancies through nine. It has zero rough and terminal coordinates and grouped affine cofactor on the nine labels. Also \(\Delta(l)=0\). The group of \(D_1\) is a constant cofactor through \(EH_{10}\); its four marked original reads on \(l\) force this group zero by the sign test. Thus \(D_1=-(u/2)\nu\) physically.

The penultimate honest donor cannot be the early copy \(u^-\): at this donor its sole receiving label \(u\) would make the receiver's first moment \(uQ_0\), but \(Q_0=\Lambda_u u\) and the canonical value is \(Q_1=\Lambda_u u^2/2\). Thus the penultimate donor is a singleton \(z\). Its zeroth and first moments are individually exact, and the last honest stage is its sole honest receiver, hence \(z=2u\). In particular \(v_0(z)=\lambda_z z/\lambda_+\ne0\).

The groups of \(D_2,v_0\) are affine and their first two \(T\)-marks annihilate \(l\). If independent, their marks provide every cubic cofactor and the sign test fails. Hence \(D_2-\beta v_0\) is a physical repeat contrast. The actual penultimate and terminal coordinates give
\[
                 D_2=-\frac{\lambda_+u^2}{3}v_0-\frac{\lambda_+u^3}{3}\delta .
\]
Algebraically fold the repeat as in section 1, now with \(Q'_j=\bar Q_j-\lambda_+u^j\overline{v_0}\). Put \(\nu''=\lambda_+\overline{v_0}\). Since \(z=2u\), the folded corrected moment rows are
\[
   Q'_0=\lambda'^\mathsf T T-\nu'',\quad
   Q'_1=\lambda'^\mathsf T T^2/2-(z/2)\nu'',\quad
   Q'_2=\lambda'^\mathsf T T^3/3-(z^2/3)\nu''.
\]
The last folded donor is \(z\). Its preceding distinct donor yields the same impossible penultimate second residual from section 2. This finishes the remaining physical order.

This supplemental veto does not assume that the two honest stage rows are duplicates at any point. In sections 3–4 the exact equalities are consequences at actual graded profiles; cofactor ratios and weighted merges are used solely in the moment equations.
