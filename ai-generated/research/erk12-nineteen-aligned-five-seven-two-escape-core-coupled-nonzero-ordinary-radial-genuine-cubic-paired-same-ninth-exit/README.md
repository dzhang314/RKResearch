# A genuine cubic radial marker with active origin cannot have both early pairs

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), suppose \(M_3=XM_2\) with \(M_2\) genuinely quadratic, and actual stages \(6,7\) share a clock and actual stages \(8,9\) share another. Then both origin statuses satisfy the finite scale restriction in §2. With an \(h\)-active literal origin these two repeated pairs are impossible. The \(h\)-silent repeated-pairs case remains in one degree-138 field, and the distinct \(8,9\) chronology is not excluded. Unrestricted real ERK12 remains **19–20**. Written characteristic-zero proof with exact replay, not native Lean.

## 1. The genuine old paired marker has a constant head pivot

Use the [same original first-five frame and paired slopes](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-paired-exit/README.md#1-the-pair-fixes-one-exact-scale-field), but do not assume the quotient \(M_2\) is affine. In normalized clocks \(X=c/t\), \(t=c_3\ne0\), put \(A=D_5(2t)\ne0,\ B=D_5(t)\), \(\rho=(16B-5A)/(3A)\). The actual stage 3 and paired stages 4,5 fix
\[
 P(X)=-4D_5(tX)/(3A),\qquad
 m(X)=1/3+\frac{A+4B}{3A}(X-2)+\kappa(X-1)(X-2).
\]
The true marker is \(P=mV+W\) at nondirty nonterminal nonzero clocks. At a silent literal origin it also holds at nonliteral numerical origins by the lower marker; at an active literal origin no division by numerical zero is made.

Let \(S\notin\{0,1,2\}\) be the physical sixth/seventh label and \(T_2=3S^2-15S+20>0\). The two distinct heads use the same compensated affine \(W\)-line, whose virtual zero-head value is \(-S^3T_2/12\) and whose slope is \((14-3S^2-3S)/12\). The marker on those two actual heads therefore gives
\[
 \kappa=\frac{S-\rho}{4(S-1)},\qquad
 \mathcal L(S,t)=\frac{16D_5(tS)-AS^3T_2}{S-2}=0 .
\]
The displayed polynomial division is exact. Put \(\sigma=1+\kappa,\ \sigma_N=(15S-7)A-16B=12A(S-1)\sigma\). The actual compensated five-input fit has old driver \(W_0\) with \(V\)-coefficient of degree two and leading coefficient 1. The two full old pairs make
\[
       m+W_{0,V}=\sigma K,\qquad K=(X-2)(X-S),\qquad J=(X-1)K .
\]
The numerator \(P-W_0(X,0)\) vanishes at both pair anchors, so \(N=(P-W_0(X,0))/K\) is polynomial of degree at most three, and at an actual base receiver off the filled pair labels, \(\sigma V=N\). These assertions remain undivided when \(\sigma=0\). Let \(x=X_8=X_9\). It cannot be \(1,2,S\) by the [actual active fibre cap](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md): \(1\) already contains physical 3 and \(2,S\) are full. The original rebate is \(\Delta(x)=-5xJ(x)\), independent of head. An active numerical origin at eighth would have \(V=W_0=0\), duplicating the active literal origin. For a silent origin and \(x=0\), the two lower markers with equal driver rebate zero force equal heads if \(\sigma\ne0\); if \(\sigma=0\) the earlier base requires \(N(0)=0\) whereas \(P(0)\ne0\) and \(W_0(0,0)=0\). Thus \(x\ne0\) in either status.

For the three paired grade-six equations write the original baseline as \(A_i+V(B_i-\ell_i J)\), and the same-clock donor correction \(E_i(x,V;x)\) as in the [paired compensated formulas](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-paired-same-ninth-exit/README.md#1-the-original-paired-frame-including-a-canceled-pole). If \(\tau\) is the actual tap from ninth to eighth, the difference of the two markers gives
\[
             \sigma(V_9-V_8)=5x(x-1)\tau .
\]
If \(\sigma=0\), then \(\tau=0\) and the two distinct heads at a nonzero common clock force \(A_0(x)=A_1(x)=0\). Their quotient polynomials \(a_i=A_i/(X^2K)\) have nonzero resultant \(-S(S-2)^2/(144T_2)\), checked on the original fit. Hence \(\sigma\ne0\). Subtract the original eighth calibration from the ninth, multiply by \(V_8\), and use the preceding difference and \(\sigma V_8=N(x)\). This gives
\[
                       N(x)E_i(x,V_8;x)=5x(x-1)A_i(x).
\]
No old head was divided out in this deduction. The factor \(V_9-V_8\) is nonzero by local rank; it is the only head factor canceled. The result is therefore independent of whether the literal origin supplies extra square constraints.

## 2. Full characteristic-zero scale projection for both origin statuses

For the original first two donor equations, put
\[
 E_0=-Sx(x-1)K R_d/T_2,\quad E_1=K(e_1+V_8),\quad
 R_d=-3S^2+2Sx+11S-5x-10 .
\]
Take \(\widehat a_0=12T_2a_0,\ \widehat a_1=4T_2a_1,\ \widehat e_1=T_2e_1/X\), and \(P_*=12AN\). Ordinary division of \(-16D_5(tX)-12A W_0(X,0)\) by \(K\) defines \(P_*\): its remainder is \(-(X-2)\mathcal L\). The two necessary equations, after the physically valid factors are removed, are
\[
\begin{aligned}
 F_0&=-S R_dP_*-5Ax^2\widehat a_0=0,\\
 F_1&=xP_*\sigma_N\widehat e_1+(S-1)T_2P_*^2
           -15Ax^3(x-1)\sigma_N\widehat a_1=0 .
\end{aligned}
\]
The factor \(x-1\) of the second equation is exact modulo \(\mathcal L\); use its quotient. The degree caps in \(x\) are 4 and 5. Their exact resultant, after removing \(T_2^4\) which is nonzero for real \(S\), gives \(\mathcal C(S,t)\) of bidegree \((34,65)\). Taking its resultant with \(\mathcal L\) in \(S\) gives degree 342 in \(t\), with factorization, up to a constant,
\[
     t^4 A^{12}(A-2B)^4(A-704t^5)^{24}F_{138}(t).
\]
The replay checks exact factorization and irreducibility of the two quintics and \(F_{138}\). This double projection assumes no nonvanishing of a physical polynomial leader when forming a necessary resultant: any finite common root makes the relevant resultant zero.

* **\(A-2B=0\):** \(\mathcal L\) has an exact \(S-1\) factor. Use the quotient since actual \(S\ne1\). At \((p,t)=(23,3)\) its true cubic leader is a unit and its gcd with \(\mathcal C\) is constant.
* **\(A-704t^5=0\):** the \(S^4\) coefficient of \(\mathcal L\) is exactly zero. At \((23,5)\) the resulting exact cubic has a unit leader and constant gcd with \(\mathcal C\).
* **\(F_{138}=0\):** at its simple place \((29,2)\), the full degree-four \(\mathcal L\) and \(\mathcal C\) have reduced gcd \(S-7\). At this residue the two original \(x\) equations have full degrees 4 and 5 and reduced gcd \(X-17\).

In order, the scale is integral at each indicated place of its irreducible field, the applicable unit-led \(S\)-equation makes actual \(S\) integral at extensions, and the full original \(x\)-equation in the remaining field makes actual \(x\) integral. Thus these checks cover every conjugate and every extending harmonic and clock residue. In particular on the remaining field \(S,x\) have residues \(7,17\) above \((29,2)\), with all paid-inverse and marker divisions used next units. The silent case is restricted to this field, not excluded by this step.

## 3. Exclude the active degree-138 case with the actual square at tenth

An \(h\)-active literal origin makes the true origin square homogeneous there. Thus \(q=-3k_5X/2\) and \(\mathcal R=R_0+k_5R_1\) by interpolation at \(0,1,2,S\) in the paired frame. The true eighth head is \(N(x)/\sigma\). Its original square recovers \(k_5\) by a unit coefficient. Since the actual ninth head differs and lies on the same marker line, it is the other root of the same actual pointwise square:
\[
      V_9=\mathcal R(x)-q(x)m(x)-V_8,\quad W_9=P(x)-m(x)V_9 .
\]
The ninth surplus \(I=W_9-W_0(x,V_9)\) gives its actual tap \(\tau=I/\Delta(x)\). The replay verifies all three actual ninth equations, the heads \(V_8,V_9=8,10\bmod29\), and \(k_5=6\bmod29\).

At a prospective tenth clock use the three original grade-six rows and, off numerical origin, the true lower marker. The two donor columns use the actual ninth surplus in the \(W\) input. The augmented marker row on \((V,\tau_8,\tau_9,1)\) is \([K\sigma,\Delta,\Delta,-KN]\). Subtract one donor column from the other: its last entry in the marker is zero, and every increment in the constant donor is independent of the trial clock because the two donor rebates are equal. The augmented determinant has degree at most nine: the head, remaining varying donor, and base constant columns have degrees at most \(3,1,6\) overall and \(2,0,5\) in the marker. Its exact factors are
\[
                (X-1)(X-2)^2(X-S)^2(X-x)^2 .
\]
At \(1\) the old third row solves the same equations. At \(2,S\) the head and constant columns vanish for their whole original affine pair lines. At \(x\) the two earlier receiver rows, padded with their genuine chronological taps and zeros to later stages, give independent null vectors because their heads differ; hence every \(3\times3\) minor vanishes at \(x\), and the augmented determinant and its derivative vanish there.

If active physical tenth were at exact numerical zero, its true \(V=0\). The three original grade-six rows at \((X,V)=(0,0)\) then have zero base terms and a unit rank-two donor matrix, checked at the selected place. Thus its taps to eighth and ninth are zero, making \(W=0\) and reproducing the active literal origin. This excludes zero **without** using the lower marker there. The filled pair labels \(2,S,x\) are unavailable. At label 1 the true rank-three system forces the old padded solution. At another clock the residual quadratic has a full unit leader, so the actual tenth would be integral. Its two simple residue roots are both checked in the quadratic residue field. In each, rank three fixes the actual head and taps, and the resulting original square residual is nonzero. This excludes the repeated-pairs active case, and uses no assumption that the original silent square has the active origin zeros.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
