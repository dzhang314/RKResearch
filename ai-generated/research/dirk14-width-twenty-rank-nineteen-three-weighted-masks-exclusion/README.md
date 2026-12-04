# Three quadratic masks cannot all carry raw weights at rank nineteen

**Theorem (real, scoped).** In an original ordinary real lower triangular 20-stage Runge–Kutta tableau of order fourteen with true ranks \((e_6,e_7,e_{11})=(13,14,19)\), suppose the genuine quadratic defect \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\) has three distinct nonzero-defect classes. A class specifies both its numerical clock and its nonzero value of \(\mathbf g\). Then at least one of the three classes has zero ordinary weight at **every** physical row. The stronger statement that all three have only zero individual weights is not claimed. The weighted pools of each class are already zero and may have either sign on individual rows. The real stage interval remains 20–21.

Grade is rooted tree size minus one. Use \(E_j,F_j\) for the true numerical and pure spaces, \(C\) for the clock matrix, \(B=\operatorname{diag}(\mathbf b)\) for ordinary same-coordinate weight multiplication, and \(M_j=\operatorname{Ann}E_{13-j}\) for the adjoint spaces. Write \(U_f,U_r\) for the maximal invariant parts of \(F_6,M_6\), respectively. Their invariance is under the true diagonal clock.

## 1. Three raw-live classes determine both cores

By the [rank-nineteen pooled-mask theorem](../dirk14-width-twenty-rank-nineteen-quadratic-defect-pooled-masks/README.md#4-actual-masks-and-the-terminal-condition), the disjoint actual indicators \(\boldsymbol\chi_\nu\) of the classes lie in \(F_4\), and each class's ordinary weights sum to zero. Assume each class has at least one nonzero raw weight. Then \(B\boldsymbol\chi_\nu\) are three independent physical covectors (their supports are disjoint). The actual grade \(4+9=13\) pure pairing gives \(B\boldsymbol\chi_\nu\in M_4\). Each is supported on a single clock, so its line is invariant and lies in \(U_r\). The unweighted indicators similarly span an invariant space in \(F_6\). The [forward cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#1-the-forward-invariant-cap-improves-from-four-to-three) and [reverse cap](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md) now give
\[
 U_f=\operatorname{span}\{\boldsymbol\chi_1,\boldsymbol\chi_2,\boldsymbol\chi_3\},\qquad
 U_r=\operatorname{span}\{B\boldsymbol\chi_1,B\boldsymbol\chi_2,B\boldsymbol\chi_3\}\subset M_4 .
\]
In particular \(B:U_f\to U_r\) is an isomorphism. The [rank-nineteen Gaussian transfer](../dirk14-width-twenty-rank-nineteen-local-terminal-singleton-split/README.md#2-the-zero-coupling-gaussian-exclusion-requires-only-u_rsubset-m_4) proves weighted moving coupling is nonzero whenever \(U_r\subset M_4\) at core rank three. It has no terminal-fold premise in this use. The [invariant-fourth theorem](../dirk14-width-twenty-rank-nineteen-invariant-fourth-exclusion/README.md) forbids \(M_4=U_r\), so the degree cap on the fourth adjoint gives \(\dim M_4=4\). The strict gains to \(\dim M_6=6\) give \(\dim M_5=5\).

Use the [actual one-exit bands and weighted coupling](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#2-weighted-multiplication-is-either-pure-core-or-injective-on-the-head). There are forward and reverse head representatives \(\mathbf w,\boldsymbol\eta\) with
\[
 F_6=U_f+\mathbf w\mathcal P_2(C),\quad F_7=U_f+\mathbf w\mathcal P_3(C),\qquad
 M_6=U_r+\boldsymbol\eta\mathcal P_2(C),\quad M_7=U_r+\boldsymbol\eta\mathcal P_3(C),\qquad
 B\mathbf w\equiv p\boldsymbol\eta\pmod{U_r},\quad p\ne0 .
\]
Here \(p\) is a constant, since the two invariant dimensions both equal three. Products with polynomials of a diagonal denote componentwise values. The two ordinary weighted pairings used here are \(B F_6\subset M_6\) and \(B F_7\subset M_7\), against \(E_7\) and \(E_6\) respectively. In each degree the map is injective on its band modulo the core, and is an isomorphism on the core itself. Thus **the two separate maps** \(B:F_6\to M_6\) and \(B:F_7\to M_7\) are isomorphisms by the equal dimensions in each degree.

## 2. The numerical fibre count gives actual clearing

Choose \(\boldsymbol\eta\) locally orthogonal to \(U_r\), and let \(t\) be its number of effective numerical labels. Here effective means its actual physical restriction to that clock is nonzero. At a fibre \(c=\rho\), \(E_6=\operatorname{Ann}M_7\) imposes the restrictions of \(U_r\) and \(\boldsymbol\eta\) on vectors supported at the fibre. On such a vector, purity is additionally equivalent to annihilation by the restriction of \(\mathbf b\). Indeed the exact scalar evaluations against \(\mathbf b\odot\mathbf c^{\odot j}\), \(0\le j\le6\), are moments of its scalar profile of degree at most six. Their vanishing implies zero profile by the positive scalar square integral; on the single fibre all seven equations are multiples of the \(j=0\) equation. This justifies the actual fibre calculation, without identifying distinct equal-clock rows.

Let \(r\) count numerical fibres where the local \(\mathbf b\)-restriction adds one independent covector beyond \(U_r\) and \(\boldsymbol\eta\). A diagonal-invariant subspace decomposes into its literal fibre-supported components. The preceding ranks therefore give
\[
                          3=\dim U_f=20-3-t-r .
\]
The true shifted Legendre vector \(L_7(\mathbf c)\in F_7\) can be written \(\mathbf u+\mathbf wS(\mathbf c)\), \(\mathbf u\in U_f\), \(\deg S\le3\). Its exact weighted identity modulo \(U_r\) is
\[
             \mathbf b\odot L_7(\mathbf c)\equiv
                        p\boldsymbol\eta\odot S(\mathbf c)\pmod{U_r}.
\]
At any nonroot of \(L_7\), the local \(\mathbf b\)-restriction adds no independent direction. Thus \(r\le7\), and \(t\ge7\).

Both possible values of the fourth pure rank have \(f_5=5\): if \(f_4=4\) this is the strict gain and its upper cap, while if \(f_4=3\) then \(F_4=U_f\) and its actual outgoing grade-four two-detector gain gives \(f_5\ge5\). The true \(F_5\) quotient by \(U_f\) is consequently \(\mathbf w\mathcal P_1(C)\) modulo \(U_f\) (clock advance bounds its degree by one, and both dimensions are two). In particular we may use a genuine \(\mathbf w\in F_5\). The actual rooted product \(\mathbf g\odot\mathbf w\) is in \(F_7\), and can be written \(\mathbf u_*+\mathbf wQ(\mathbf c)\) for \(\mathbf u_*\in U_f,\deg Q\le3\). Weighting gives moving term \(p\boldsymbol\eta\odot Q(\mathbf c)\), modulo \(U_r\). The actual weighted product vanishes at every numerical label outside the mask clocks. On at least \(t-3\ge4\) such effective labels the whole local \(U_r\) vanishes, so \(Q\) must vanish there. Hence \(Q=0\). Since the defect value is a fixed nonzero scalar on each mask, \(\mathbf w\) is constant on **every** physical row within that mask, not just on its weighted rows. Subtract its three constants using the actual indicators. Thereafter the head is exactly zero on the masks.

With this full clearing, the [fourth pure rank-three exclusion for three masks](../dirk14-width-twenty-unmarked-full-eleven-cleared-masks-grade-four-three-stop/README.md) transfers. The low proof uses the two literal tap constraints from \(A\mathbf g,A(C\mathbf g)\), the within-class constancy through grade seven, the genuine \(F_5=U_f+\mathbf w\mathcal P_1(C)\), and \(L_7(0)\ne0\). Its only ordinary-weight use is the supply of distinct exterior labels for scalar square tests. Those tests are unchanged because every scalar polynomial sums to zero against the weights **within** each mask (fixed clock and zero pool). Thus exterior scalar quadrature is exact and has at least seven weighted numerical labels. No adjoint vanishing or terminal premise from that other rank chart enters its low calculations. Both its distinct-clock and split-clock contradictions apply. Therefore \(f_4=4\), and the same bands now allow the cleared representative \(\mathbf w\in F_4\).

## 3. The genuinely projected mask and exterior rows

Causally project \(U_r\) in reflected physical order, using the earliest raw nonzero pivot of each of its three class vectors. Denote reduction by \(\pi\), zero reinsertion by \(E\), \(Q_0=I-E\pi\), the reflected original and retained clocks by \(Y=I-C\) and \(X\), and the reflected transpose and projected operator by \(N\) and \(N'=\pi NE\). The operator \(N'\) is lower triangular, and \(Q_0\) commutes with \(Y\). Let \(\mathbf v=\pi\mathbf b\) and \(\mathbf h=\pi(B\mathbf w)\), with reversal understood in these vectors. All retained mask rows have \(v_i=h_i=0\): their entire ordinary weight block was one of the actual pivot lines, and the weighted head has been cleared. Exterior rows are not changed by the projection.

Every raw exterior row has nonzero ordinary weight. If \(b_i=0\), the isomorphism \(B:F_7\to M_7\) makes the actual \(M_7\) zero at that coordinate, so \(\mathbf e_i\in E_6\). The same scalar square criterion as in §2 puts this unweighted axis in \(F_6\), and its invariant line would be in \(U_f\). Both cores are supported on the masks, so this is impossible on an exterior row. Thus there is no retained head-only row in the projected tableau.

At any exterior row with original \(c_i=1\), the true \(w_i S(1)=L_7(1)=1\) gives one common nonzero head value there. Two such exterior rows would have the same true \(E_6\) evaluations because \(E_6\) is spanned by scalar values and \(F_6=U_f+\mathbf w\mathcal P_2(C)\). Their stage difference would be in \(M_7\) and supported at a single clock. Every single-clock vector of \(M_7\) is in \(U_r\), since any nonzero head polynomial of degree at most three cannot vanish on all other \(t-1\ge6\) effective labels and cannot be cancelled there by the local core. But \(U_r\) is zero on both exterior rows. Thus there is **at most one** retained weighted reflected origin, and when it exists \(h_o\ne0\). No assumption of a weighted origin, or that it is the physical terminal, is made.

The projected exact scalar moments are unchanged because \(U_r\) is clock-local of total sum zero at every fibre. In particular there are at least five distinct nonzero weighted labels in their actual chronology: otherwise \(x\) times the square of the hull of at most four nonzero labels has positive integral on \([0,1]\) but zero quadrature.

## 4. The fourth nonzero head is earned before the rank-sixteen comparison

Let \(JP(x)=\int_0^x P(t)\,dt\), and write \(K_{N'}=XN'-N'X-(N')^2\). The actual grade spaces here have \(M_j=U_r+B\mathbf w\mathcal P_{j-4}(Y)\) at \(j=4,5,6,7\), by the true degree caps, their dimensions, and the genuine fourth-grade \(B\mathbf w\). At \(\deg P\le m\), its original scalar error before projection is in \(M_{m+1}\); original marked inputs \(B\mathbf w\,q(Y)\) lie in \(M_m\) if \(\deg q\le m-4\). Also \(NU_r\subset M_5\), \(YNU_r+N^2U_r\subset M_6\). The explicit projection correction and commutator calculation of the [Gaussian transfer](../dirk14-width-twenty-rank-nineteen-local-terminal-singleton-split/README.md#2-the-zero-coupling-gaussian-exclusion-requires-only-u_rsubset-m_4) therefore pay, in this **nonzero-coupling** case, the following linear tests:
\[
\begin{aligned}
 N'(\mathbf vP-\mathbf hq)-\mathbf v JP&\in\mathbf h\mathcal P_{m-3}(X)
        &&(m=4,5,6,\ \deg P\le m,\ \deg q\le m-4),\\
 N'(\mathbf vP)-\mathbf v JP&\in\mathbf h\mathcal P_1(X)
        &&(\deg P\le3),\\
 K_{N'}(\mathbf vP)&\in\mathbf h\mathcal P_{m-2}(X)
        &&(m=4,5,\ \deg P\le m).
\end{aligned}
\]
The commutator for degree five uses original \(M_7\); its projection correction is still in the projected \(M_6\). These are tests on the original rooted data, not an order claim about a smaller tableau.

Write \(z_1,\ldots,z_5\) for the first distinct nonzero scalar-weighted labels, in retained physical chronology, and \(V_t(x)=\prod_{i=1}^t(x-z_i)\). At a first witness \(z_t\) for \(t\le3\), a zero head would force its diagonal to vanish via the commutator at the actual pivot on \(xV_{t-1}\). The strict input prefix of this polynomial is zero, including any weighted origin. The zero output of \(xV_{t-1}^2\), within degree five, would then force its primitive at \(z_t\ne0\) to vanish because that row has zero head. But the integral of \(x\) times a nonzero square from zero to \(z_t\) is strictly positive also for negative \(z_t\). Thus the first three head entries are nonzero.

For the fourth, \(xV_3\) gives a degree-two commutator multiplier with three distinct head roots from the first three witnesses. It refunds this diagonal without assuming a nonzero fourth head. If the fourth head is zero and no origin precedes it, the unanchored square \(V_3^2\) has zero numerical output through the explicit fourth, whereas its primitive there is nonzero (of either orientation). Suppose instead the fourth head is zero and a weighted origin already occurred. The commutator on \(xV_4\) is numerically zero on its entire strict fifth prefix; its degree-three multiplier now has the **four** distinct head roots \(0,z_1,z_2,z_3\), since the actual origin has nonzero head. Hence the fifth diagonal is genuinely zero, even with vanishing fourth head.

At this putative exceptional fifth, impose the actual strict input cancellation on \(\mathbf vP-X\mathbf hq_*\) for \(P\in x\mathcal P_5,\ q_*\in\mathcal P_1\). There are four proper representative input constraints. At each of the \(d\) proper labels having different head-to-weight ratios among their earlier nonzero-weight rows, additionally require \(q_*=0\) there; this covers every earlier row of that label, while all mask and origin inputs already vanish. Thus the space of input pairs has dimension at least \(2+\max(0,2-d)\). Its primitive output on the prefix through the explicit fifth has degree-three head multiplier before enforcing the true origin root. That root comes from the literal zero output and zero scalar primitive at the weighted origin. After factoring it, the multiplier is a quadratic, with one further root at each charged proper label: comparing the two zero-output rows with distinct head-to-weight ratios at that clock kills the common multiplier value. Thus its dimension is at most \(\max(0,3-d)\), strictly smaller. These assertions about output rank use only the restricted chronological prefix: its primitive evaluation is the image of the indicated constrained multiplier space. A nonzero input pair therefore has \(JP=0\) at all five proper witnesses. Its scalar \(P\) is nonzero because \(P=0\) would force the affine \(q_*\) zero at the first three distinct nonzero-head labels. Consequently \(JP=\kappa x^2V_5\) for \(\kappa\ne0\). Yet at the fourth witness, which belonged to the strict fifth prefix, zero head requires \(P(z_4)=0\), inconsistent with \(\kappa z_4^2 V_5'(z_4)\ne0\). This excludes the zero fourth head in the only remaining placement.

## 5. Two exact rank-sixteen cuts exhaust the origin placements

The first four proper head entries are now nonzero, and the commutator on \(xV_4\) refunds the fifth diagonal via the four proper roots, whether or not a weighted origin exists. The [strict-fourth and strict-fifth marked comparisons](../dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-uniform-cut/README.md#2-exact-strict-fourth-and-strict-fifth-cuts-including-the-effective-head) use just the budgets in §4, the nonzero first four proper amplitudes, these explicit pivots, the possible single head-live weighted origin, and the absence of head-only rows. They allow different ratios at earlier repeated labels by imposing the charged polynomial roots. This covers every actual repeated exterior row here (there is no assumption of distinct ratios or a regular-pole classification). These comparisons give \(h_i/v_i\) proportional to \(z_iV_4'(z_i)\) at the first four witnesses. Both of their final same-exponent tests use only that calibration and the actual origin root when it appears. If the origin precedes the fourth, the exponent is anchored at both cuts; if it follows the fifth or does not exist, the exponent is unanchored at both. The exact [mixed-exponent comparison](../dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-mixed-cut/README.md#2-exact-mixed-elimination-including-all-guards) instead applies if the origin occurs between the fourth and fifth. These are all placements because the proper clocks are nonzero. The final fifth amplitude itself need not be nonzero for these comparisons; only the first four are divided by. Each placement contradicts the exact rank-sixteen arithmetic.

Thus the three masks cannot all have raw live weights. The proof does not discard pooled-zero classes from the original tableau, and does not settle a case with one or two weighted masks.

## Replay

Both modes pin the genuine parent scopes, rerun the three exact chronological gates, and independently check the local rank count, the charged fourth-to-fifth origin root refund, and the forced nonzero derivative at the fourth witness. This is a scoped written proof with exact algebraic replay, not a Lean-native whole-tableau result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
