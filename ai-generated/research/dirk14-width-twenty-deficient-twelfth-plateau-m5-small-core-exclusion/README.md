# The deficient \(M_5\) plateau has neither a one-axis compact reverse core nor a zero forward core

**Theorem.** Suppose an original real ordinary lower triangular twenty-stage order-fourteen tableau has a deficient twelfth plateau and true ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,17,18,19,19).
\]
In the causal nineteen-row scalar section of \(E_{11}\), the dimension \(k\) of the largest invariant reverse core at grade six must be **two**. The true forward invariant core at grade six must have dimension \(z=1\) or \(2\). The original missing covector has at most six physical supporting rows. The \(k=2,z=1,2\) cells remain open in this packet. No unrestricted change to the real 20–21 stage interval is claimed.

## 1. Exact flags and local support

Use the [deficient plateau](../dirk14-width-twenty-deficient-twelfth-plateau/README.md) and [marked terminal reduction](../dirk14-width-twenty-deficient-twelfth-plateau-terminal-reduction/README.md). A grade is tree order minus one. Put \(W=E_{11}=E_{12}\) and let \(\eta\) span its annihilator, with physical support \(I\) at one clock. Then \(C(2)\), \(f_6=5,f_7=6\), and \(E_7=E_6+CE_6\) hold at the original tableau. The literal terminal is marked by \(e_s\in E_7\), \(b_s\ne0\), \(c_s=1,\ \eta_s=0\); the physical first row is zero. The usual [two adjoint corrections](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md), §1, vanish on \(W\), and keep the exact order and all spaces through twelve. Make the original \(D_1=D_2=0\) this way, so \(Ae_s=0\).

Use \(M_j=\operatorname{Ann}E_{13-j}\) in reverse chronology, and \(M_7^0=\operatorname{Ann}E_6\cap\{z_s=0\}\). The compact causal section omits the latest supporting row of \(\eta\) and keeps exact scalar moments, the true reflected scalar primitive memberships \(D_j'\) and actual lower triangular chronology. Its \(\bar M_3,\ldots,\bar M_7^0\) have ranks \(1,2,4,5,6\); the last rank uses \(e_s\notin E_6\), the usual anchored \(x(1-x)\) Gram. In this array use §1 of the [reverse one-escape argument](../dirk14-m4-cubic-hiding/README.md) and the [\(M_5\) three-core exclusion](../dirk14-m5-reverse-three-core-exclusion/README.md). Their proofs need **only** the scalar moments, exact first two primitive mates, actual clock/transpose memberships through \(M_7^0\), and the marked terminal. They do not require compact order fourteen. The latter proof's signed projected grade-five/six bank then excludes compact \(k=3\); consequently \(k\le2\).

As in the compact intertwining argument, \(M_j=P^{\mathsf T}\bar M_j+\mathbb R\eta\), where \(P\) restricts to retained coordinates. The actual reverse core \(U\) is the lift of the compact invariant core, hence \(\dim U=k+1\). Choose the lifted head \(q\) nodewise orthogonal to \(U\). In actual physical grade notation the bands are
\[
 \begin{split}
 M_3&\subset U+q\mathcal P_{1-k},\qquad
 M_4\subset U+q\mathcal P_{2-k},\\
 M_5&=U\oplus q\mathcal P_{3-k},\qquad
 M_6=U\oplus q\mathcal P_{4-k},\qquad
 M_7^0=U\oplus q\mathcal P_{5-k}.
 \end{split}
\tag{1}
\]
Head powers and backward caps are valid on at least \(7-k\) true supported clock labels; otherwise the terminal-zero grade-seven bank would be clock invariant, contrary to compact noninvariance. The actual cubic \(d=D_3\) is independent of \(\eta\): its compact image is nonzero by the incompatible diagonals \(y/2,y/3\) at the first weighted proper row in the compact reverse chronology. Thus \(M_3=\operatorname{span}(\eta,d)\).

For clarity, the saturated clock closure \(D_\infty\) of \(E_7\) is exactly \(\operatorname{Ann}U\): its annihilator is the largest invariant subspace of \(\operatorname{Ann}E_7\). On any single clock its restriction is just that of \(E_7\), hence of \(E_6\). If \(m=|I|\) and \(l=\dim E_6|_I\), the covectors supported on \(I\) killing that trace form an \((m-l)\)-dimensional subspace of \(U\). The true \(E_6 E_6\subset W\) makes the local trace totally isotropic for the nonsingular form with diagonal \(\eta|_I\); hence \(l\le m/2\). The original plateau already pays \(m\ge4\). Therefore \(k\ge1,\ m\le2(k+1)\), and at \(k=1\) we have \(m=4,l=2\) and \(U\) is entirely on \(I\).

For later forward transfers, write \(V=U_f\), \(z=\dim V\). The [shared low strip](../dirk14-width-nineteen-full-eleven-dispatch/README.md), §2, obtains the actual forward \(F_6=V+w\mathcal P_{4-z}\), \(F_7=V+w\mathcal P_{5-z}\), and backward caps \(F_i\subset V+w\mathcal P_{i-2-z}\) using only the two detector arguments, pure unit increase, and genuine grade-seven budgets. Its cap \(z\le2\) uses the [forward three-core proof](../dirk14-m4-forward-core-at-most-two/README.md), §§1–3 (as audited there for \(M_5\)); the other possibility \(z=3,f_4\ge3\) makes invariant \(F_4=V\) and two detectors would require \(f_5\ge5\). The same literal \(e_s=G(c)+u_s+wS(c)\), \(G=xL_7'/56,\deg S\le5-z\), gives the genuine \(E_8=\mathcal P_7(c)\oplus V\oplus w\mathcal P_{6-z}\). Here \(e_8=15\) and both literal endpoint zeros of the forward strip distinguish the scalar part. The numerical ladder \(B_j=\sum_{i=0}^{j-8}C^iE_8\) and its head degrees are precisely those of that source: compare successive inverse clock shifts of \(M_5=U+q\mathcal P_{3-k}\) on \(7-k\) labels, and reduce scalar products by the terminal \((x-1)G\) identity. Thus
\[
  \operatorname{Ann}B_j=U+q\mathcal P_{11-k-j},\qquad
  B_j=\mathcal P_7(c)\oplus V\oplus w\mathcal P_{j-2-z}
       \quad(8\le j\le12-k),
\]
with \(B_{12-k}=D_\infty\), dimension \(19-k\). These are numerical clock spans, not an automatic equality with true \(E_9\) or \(E_{10}\). The original \(E_8|_I=E_6|_I\) also follows from this single-clock trace or from the initial \(E_7\to E_8\) unit clock step of the plateau.

## 2. The plateau forces visibility at \(k=1\) and gives an exact profile-pair test

The only possible lost products in this gain placement have complementary grades \(3+10\) or \(4+9\), by the original plateau. The cubic part at grade three is generated by \(h=Ac^{\odot 2}-c^{\odot3}/3\). Any scalar factor at the support \(I\) is constant. If a cubic product is lost, then \(h\eta\in U\cap M_4\setminus M_3\): the inclusion follows since \(h E_9\subset E_{12}\) and the covector is clock local, and nonmembership says exactly that some actual \(h E_{10}\) pairing is lost. If \(k=1\), this puts all of the two-dimensional \(U=\operatorname{span}(\eta,h\eta)\) inside \(M_4\) and forces \(d\) to have a nonzero constant head coefficient modulo \(U\). But \(Yd\in M_4\) as well, and its head is independent of that of \(d\) on the actual supported labels. Since the original \(M_4\) has rank three, it cannot contain both independent head directions and all of \(U\). Cubic loss is impossible here.

Thus at \(k=1\) there is a genuine quartic \(p\in F_4\) with \(p\eta\in U\setminus M_4\). This uses \(p E_8\subset E_{12}\) but loss on \(E_9\); a scalar grade-four term contributes no difference at \(I\). Then \(U\cap M_4=\mathbb R\eta\), \(h\) is constant on \(I\) from \(h\eta\in U\cap M_4\), and the original \(d\) is visible. In fact
\[
                 M_4=\operatorname{span}(\eta,d,Yd).
\tag{2}
\]
The quartic \(p\) is nonconstant on \(I\), so \(E_6|_I=\operatorname{span}(1,p|_I)\) by \(l=2\). The true \(p^2\in E_8\) has that same trace, so there are exactly two \(p\)-amplitudes on \(I\). Their \(\eta\)-pools vanish separately because \(\eta(1)=\eta(p)=0\). As \(m=4\) and every supporting \(\eta_i\ne0\), the two classes have two physical rows each. Every true \(E_6\) input has equal values within each pair. The two pair differences span \(U\). In particular \(U\) kills **every pointwise product of \(E_6\) inputs**, including ones whose true grades are nine or ten. This is a consequence of the actual pair trace, not a general multiplication closure of \(E_6\).

For \(k=2\), \(M_3\subset U\). The original \(M_4\) and \(U\) have equal rank three. If \(M_4=U\), a quartic product cannot be lost because every \(p\eta\) is local in \(M_5\subset M_6\), hence in \(U\). The loss must be cubic. If \(M_4\ne U\), then (1) gives \(M_4\cap U=M_3\), so the cubic loss is impossible and the loss must instead be quartic. No other rank alternative is asserted here.

## 3. A zero forward core is impossible

This part covers either \(k\). If all numerical \(q\) pools are zero, every raw \(q\)-active clock has nonzero pooled \(qw\): otherwise its local \(q\) covector kills the local generators \(1,w,V\) of \(D_\infty\), hence lies in \(U\), contrary to nodewise orthogonality. By (1) and the genuine \(F_6=w\mathcal P_4\) bank, \(qw\) kills powers through \(9-k\), so at least \(11-k>7\) labels have nonzero pooled \(qw\). Pair the localized literal terminal relation with \(q\); it forces \(S=0\). With \(V=0\), a \(q\)-active clock must then be one of the seven \(G\)-roots, since the literal terminal is \(q\)-zero. Contradiction.

For live pools, the [clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md), §2, uses the exact true \(F_3,F_6,E_8\) bands and \(D_\infty\) to exclude at least ten head labels. At \(k=1\) at least ten are necessary, so it is impossible. At \(k=2\) the same source and [nine-head residual](../dirk14-m5-zero-forward-nine-head-residual/README.md), §§1–2, give the seventeen actual clean/head classes and their exact weights. No conclusion about their **raw** duplicate count from that residual is imported. In the [two-reverse zero-forward proof](../dirk14-m5-two-reverse-zero-forward-exclusion/README.md), §1, the \(M_4\ne U\) exit uses the true grade-nine \(h wR\) products and the sharp class signed row; (1) and the class algebra are exactly its premises. For \(M_4=U\), use §§2–4 with its causal class-sum projection \(\pi\). The old bound \(\operatorname{rank}(\pi N U)\le1\) is repaid: \(N d\in M_4=U\) and \(N\eta\in\mathbb R\eta\) kill two independent directions in the physical rank-three \(U\). Rank zero is impossible by the true first proper scalar row's \(y,y^2\) primitive reads. The same exact projected affine head cap, calibrated quartic and ratio cancellations follow, without imposing any stage count on the raw class sums. Thus \(z=0\) is impossible for both \(k\).

## 4. One compact axis and one forward axis are impossible

Use §§1–2 of the [one-one proof](../dirk14-m5-one-one-original-complete/README.md) with effective dimension eighteen and bands (1). Its all-zero \(q\)-pool obstruction asks for at least nine active \(qw\) labels while the terminal identity could supply at most seven fixed \(G\)-roots and one extra core clock. Its nonlocal \(h\) obstruction, scalar mask reduction and \(f_4=3\) exclusion use only the genuine low forward rank, the same numerical head count, and the [local fourth](../dirk14-m5-one-forward-local-fourth-reduction/README.md) and clean-class gates. The local mask case has true \(v=wL(c)\in F_4\), \(v^2=wP(c)\in F_8\) with the same degrees, and terminal remainder \(L^2G+SP\).

At zero terminal remainder, the [no active pole](../dirk14-m5-one-one-local-identity-no-active-pole/README.md) and [active pole](../dirk14-m5-one-one-local-identity-active-pole/README.md) proofs use the same effective eighteen-dimensional trace, true \(bH\in M_3,\ bv\in M_4\), and same-clock causal trace coordinates. Their error budgets use \(U\subset M_5\) and \(A^{\mathsf T}U\subset M_6\) or \(M_7^0\), not dimension one of the raw discarded rows. The calibrated class/pole signed traces and exact scalar two-cut tests therefore apply in these cases. The case of nonzero remainder gives the same nine head labels and eighteen-dimensional class algebra, with the genuine sharp \(qw\) weights. Use **only §1** of the [visible cubic contradiction](../dirk14-m5-one-one-invisible-literal-suffix/README.md): the actual grade-ten \(v w R\) class products and the nine-head divided differences make the reflected \(d\) invisible, contrary to (2). Stop before any later-copy count, raw suffix or equality \(E_{10}=D_\infty\).

## 5. One compact axis and two forward axes are impossible

The actual \(f_4=3\) exit from [visible escaping](../dirk14-m5-one-reverse-two-forward-visible-escaping/README.md), §1, is purely forward after the lifted numerical strip is paid. It gives two genuine \(F_4\) local masks and the clean quartic identity, contradictory by the cheap clean gate. It does not use live signed pools for this rank exclusion. Thus \(f_4=2\).

### Invariant fourth

If \(F_4=V\), the invariant two-detector argument forces \(f_5=4\). The two literal forward masks and genuinely graded \(w,Cw\in F_5\) follow as in [visible invariant](../dirk14-m5-one-reverse-invariant-visible-exclusion/README.md), §1. Equations (1)–(2) give exactly \(E_9\cap D_\infty=B_9\), \(E_{10}\cap D_\infty=B_{10}\) by taking sums of annihilators. Every mask/head product \(Hw\) and the three endpoint-zero true \(F_{10}\) squares \(w^2,w(Cw),(Cw)^2\) kill \(U\) by §2. Thus \(Hw=0\) by the old single-clock \(F_9\) refund, and the only remaining case is the **no-square/no-overlap** branch in §2 of that packet: the two Jacobi comparisons give \(w^2=wP(c)\), \(\deg P\le4\), hence \(G+SP=0\) and the genuine clean quartic contrast. That branch uses neither individual raw row limits nor nonzero \(q\) pools. The paid first two primitive refunds and fixed Lobatto clean gates exclude it. We do not import the raw rank-one square-escape or overlap counts.

### Escaping fourth

If \(F_4\ne V\), its actual cubic \(h\in V\) is clock local: otherwise \(h,Ch\) span the rank-two \(F_4=V\). For **both** \(f_5=3,4\), and even when that clock coincides with the \(\eta\)-carrier, the genuine local products \(h w,h u_f\), \(u_f\in V\), annihilate \(U\) by §2. The true grade-nine local refund in [visible escaping](../dirk14-m5-one-reverse-two-forward-visible-escaping/README.md), §1, therefore puts them in \(V\). Thus \(h V\subset V\), \(hw=0\) by symmetry, and its nonzero amplitude indicators are genuine \(V\). For any such indicator \(H\), the localized \(H D_\infty\subset V\); \(qH\in U\) because \(q\) kills \(V\). Pairing with \(q\perp U\) gives \(qh=0\) pointwise. This proves the mask hypotheses of that source without any exception at the coincident clock.

The same source's §§2–3 now give the actual normalized \(v=Ah=w+u_v\in F_4\) (up to scaling), \(v^2=wP(c)+u_8\) and the same literal terminal polynomial. Let \(\tau\) be the extra forward core clock used there. In the zero-pool case, every raw \(q\)-active clock has nonzero \(qw\) pool by the local trace argument of §3, and \(qw\) kills powers through degree six by \(q\mathcal P_2\) on \(w\mathcal P_4\) in \(E_8\). Thus there are at least eight such clocks, forcing \(S=0\) by the localized terminal, as \(\deg S\le3\). This does not use a prior upper bound on the head count. If \(G+SP\) is identically zero, §2's grade-capped two-cut proof applies to live pools, and at zero pools the just-paid \(S=0\) makes that identity impossible. If \(G+SP\ne0\), there are exactly eight head clocks including \(\tau\), with off-\(\tau\) head amplitude \(P(c)\), \(G(\tau)\ne0\) and \((G+SP)(\tau)\ne0\). The local terminal and genuine square give the same literal class trace as §3. Only its class algebra, not a count of redundant raw rows, is needed. For live pools §3 directly pays \(bw\in U\) and the nonzero sharp \(qw\) row on all eight heads.

For all numeric pools zero, repay those two facts explicitly. By the already paid lower support and moments through six, the \(qw\) row is nonzero on all eight heads and sharp. At each \(q\)-active off-\(\tau\) clock the head has a single nonzero amplitude and the separate \(h\)-mask is \(q\)-silent. Zero total \(q\)-pool and nonzero \(qw\) give an actual nonzero signed **clean class** pool opposite the head pool. The indicator of that clean class is in \(D_\infty\) by the literal local class trace. Pair it against \(bw\in U+q\mathcal P_1\): the ordinary \(bw\) read is zero there, so the affine multiplier is zero at that clock. At least seven such labels exist, forcing \(bw\in U\). No divide by an individual weight or inference of a nonzero total \(q\)-pool is made.

In either pool case the remaining §3 contradiction uses exactly these two paid facts and the actual \(d\) visibility. The genuine class-constant \(v w\in F_{10}\) must be killed by \(q\), as its \(d\) and \(U\) pairings are zero. The local square and the nonzero exceptional \(qw\) pool force \(w\in F_4\). The genuine localized products \(w u_f\in F_{10}\) belong to the class algebra, hence to \(E_{10}\cap D_\infty=B_{10}\), and the same two-Jacobi local refund gives \(w u_f\in V\). Symmetry gives \(w^2\perp V\). Expanding \(v=w+\alpha h\) in the true square, with \(hw=0\), yields \(w^2=wP\). At the exceptional active block every true nonzero \(w\) therefore equals \(P(\tau)\). Summing the literal terminal on those head rows and using \(w\perp V\) forces \((G+SP)(\tau)=0\), contradiction. This finishes \(k=1,z=2\) with no use of a width-nineteen raw duplicate assumption.

## Replay and remaining case

The small replay checks the rank/support table, the local two-profile Vandermonde and the lifted affine-tap rank bound on rational controls. The older fixed arithmetic is imported through the exact parent statements cited above; no new all-tableau Lean proof is asserted. Remaining are \(k=2,z=1,2\), each with its cubic-loss and quartic-loss flags as in §2.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
