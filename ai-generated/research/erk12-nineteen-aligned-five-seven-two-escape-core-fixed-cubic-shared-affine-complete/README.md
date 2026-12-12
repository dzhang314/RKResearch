# The affine ordinary multiplier cannot share a fixed cubic root

**Theorem.** There is no real strict nineteen-stage aligned full-spread two-escape tableau in the multiclock core with \(bA=b(I-C)\), \((f_5,f_6)=(5,7)\), \(F_6=F_5+CF_5\), and \(\dim(W+WC)=7\), that satisfies the following [fixed-cubic chart](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic/README.md) hypotheses:
\[
             \lambda=\mu=0,\qquad Bv=hP_1(c)\ne0,\qquad
              P_1\text{ genuinely affine and dividing }G_3 .
\]
The previous [honest shared-affine theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-complete/README.md) handles fibres where every active read at the shared root is honest. The proof below excludes the remaining nonhonest and mixed fibres, where the terminal and square affine factors both vanish at that root. Constant and unshared affine \(P_1\), the other row product cases, and other width-nineteen charts are outside this result. Unrestricted real ERK12 remains **19–20**. Original-coordinate proof with exact arithmetic, not native Lean.

## 1. A nonhonest shared root requires two nonhonest active peers

Let \(a_0\) be the root of \(P_1\), and put \(\widetilde G=G_3/P_1\). In reflected units \(Y=1-c\), write \(e=1-a_0\) and \(\widetilde G(1-X)=P(X)/L\) with \(P=X^2-SX+R\) monic, \(L\ne0\). Its two roots are fixed and distinct from \(e\), which is nonzero because \(G_3\) has no root at the forward endpoint 1. Set \(\beta=bY\). At every regular active site (clock other than \(e\)) the actual ratios and feature reads are
\[
             \beta/h=LY/P(Y),\qquad v=G_3(c),\qquad
                                      w=\widetilde G(c)S_3(c),\qquad d=0 .
\]
In particular these sites are living and singleton at each numerical clock, by full local \(E_6\) rank. Any silent living site is honest, since \(Bd=Bv=Bw=0\) there by the actual products; it is at a fixed Lobatto label by the terminal marker.

Assume there is at least one nonhonest active stage at \(a_0\). There \(d=v=0,\ w\ne0\); the true terminal and square equations force \(N_1(a_0)=Q_1(a_0)=0\). On the active part of this fibre there are at most two physical positions, since its local \(E_6\) features are \(1,w\). Two such positions necessarily have different \(w\)-values. The genuine zero pairing of \(h\) with \(w\), and its zero pairing with the scalar polynomial \(\widetilde G S_3\) of degree at most five, give
\[
          \sum_{\substack{i:\ c_i=a_0\\h_i\ne0}}
                  h_i\bigl(w_i-\widetilde G(a_0) S_3(a_0)\bigr)=0 .             \tag{1}
\]
No regular active term remains in this difference; silent reads contribute zero.

If there is only one active at \(a_0\), equation (1) makes \(w=\widetilde G(a_0)S_3(a_0)\ne0\) there. Thus \(S_3(a_0)\ne0\) and \(Bw=hS_3(c)\) gives \(\beta/h=LY/P(Y)\) at that stage too. With all active labels distinct, the matched quiet inlet supplies the actual first three ratios at \(t,u,p\), all regular. The first-three determinant in the [honest inlet proof](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-inlet/README.md) would force \(u=p\). This argument only needs \(P(p)\ne0\) and \(p\) a true quiet fixed interior label, not that \(p\) differs from \(e\). Therefore two actual active peers at \(e\) are necessary.

If \(S_3(a_0)=0\), neither peer can have \(w=0\) by (1) and their distinct \(w\)-values. If \(S_3(a_0)\ne0\), the actual \(Bw=hS_3(c)\) makes both \(w\)-values nonzero directly. In particular **a mixed honest/nonhonest pair is impossible** in either case. No honest quiet peer can share the fibre with these two: all three would have \(d=v=0\) and at most two independent local features \(1,w\). This also excludes \(a_0=0\), where literal origin is an additional honest coordinate with \(d=v=w=0\). From now on \(e\) is an interior reflected root.

## 2. If \(S_3(a_0)=0\), fold the equal ratios and exclude the inlet

In this case both exceptional active peers have \(b=0\) and normalized \(\beta/h=0\). Their \(h\)-pool is nonzero: in
\[
                         \widetilde G\,\mathcal B=\mathcal H
\]
the exact ordinary difference \(\mathcal B\) has residue \(-\omega_{a_0}\ne0\) at \(a_0\), because there is no quiet living peer and both exceptional weights are zero. Here \(\mathcal H\) is the true \(h\)-Cauchy measure and \(\omega\) the fixed Lobatto rule. Also \(\widetilde G(a_0)\ne0\). All regular active fibres are singleton, so the genuine \(h\)-moments through degree nine require at least eleven distinct nonzero pools.

Use the [exact weighted comparison fold](../erk12-nineteen-aligned-fifth-fibre-safe/README.md) on the two equal \(\beta/h\)-ratios at \(e\). All lower states through cost three and the final fourth read transfer, and the folded nonzero pool is allowed. This is only a paid comparison, not an order claim for a shorter tableau. The quiet scored inlet then has distinct active \(t,u,p\) followed by true quiet \(p\). The quiet \(p\) is interior fixed and \(p\ne e\) by the saturated exceptional fibre. If both \(t,u\) were regular, the earlier first-three rational contradiction would apply. The exceptional \(e\) cannot be \(t\), because the first ratio is \(-1/t\ne0\); thus \(u=e\), and its ratio zero gives \(p=2t\).

The true regular ratios at \(t,p\) with \(L=-P(t)/t^2\) now give
\[
                    4(t-e)P(t)+(2t-e)P(2t)=0.
\]
Indeed the true matched \(p\)-ratio at \(u=e,\ p=2t\) is \((2t-e)/(2t(t-e))\). All cross-multiplied denominators are actual inlet guards. At the simple split prime 653 the five fixed interior roots reduce to \(66,178,327,476,588\). Including a possible reflected denominator root 1, there are 120 choices of two denominator roots and distinct other ordered interior \(e,p\). At \(t=p/2\), the residual product is \(530\bmod653\), nonzero. Both characteristic-zero denominator roots and fixed clocks lift to this exact complete fixture because the fixed polynomial has unit leader and simple split reduction. Hence this case is impossible.

## 3. If \(S_3(a_0)\ne0\), the two abnormal ratios and the two possible first matches

Now both exceptional peers are living, with different \(\beta/h=eS_3(a_0)/w_i\). Neither ratio is regular: were one \(w_i=\widetilde G(a_0)S_3(a_0)\), then (1) would make the other equal too. The ordinary image of \(F_6\) is \(h[P_1 P_3^{\rm space}+S_3 P_1^{\rm space}]=hP_4^{\rm space}\), rank five. Indeed the \(P_1\) multiples have rank four, and \(S_3(a_0)\ne0\) supplies their missing affine-root value. Evaluation on the at least eleven distinct active labels is injective for these polynomials. All active positions are living. On the quiet raw plane the only adjoint restriction is the single nonzero \(\sigma\) row: if it vanished there, the literal2 axis and the required raw member of the literal4/5 repeat would both be invariant pure axes, contradicting the maximal invariant line \(\mathbb Rd\). By the same anchored raw Gram argument as in the fixed-cubic proof, \(\dim(F_6\cap\ker B)=2\) now gives exactly three nonorigin quiet raws. With four mandatory honest silent nonroot sites, the physical budget is \(H+3+4\le19\); the at least eleven nonzero pooled labels and the doubled \(e\) imply \(H\ge12\). Therefore \(H=12\), all expected positions are occupied, and there is no quiet fixed site at a root of \(G_3\). Literal origin cannot be active because \(P_1(0)\ne0,\ v_1=0\), and it is not in the nonorigin raw count. It is therefore among the mandatory honest nonroot sites. This proves all three \(G_3\)-roots are interior, with exactly two interior honest quiet scores.

In reverse order either the first genuine quiet score is earlier than the unequal repeat at \(e\), or the unequal repeat occurs first. The paid comparison yields respectively a genuine quiet match or the two-peer contrast match. We treat the two orders separately.

## 4. Genuine quiet first: transfer the literal and finite obstructions

Suppose a genuine quiet score precedes the second exceptional active. At the first match \(p\ne e\), the regular first-three contradiction forces one of \(t,u\) to be the first \(e\). The exact algebra in the honest inlet theorem reconstructs \(t,u,L\) from the fixed denominator, exceptional and \(p\) labels. That algebra uses only the paid actual ratios at \(t,u,p\) and the regular formulas at the two regular reads; it does not use the value of \(w\) at the exceptional read.

The second \(e\) cannot be the next recipient after quiet \(p\). The actual \(V\) has zero prefix there, so \(VA=0\) at that next read, but its normalized \(VA/h\) at \(e\ne p,0\) changes by the nonzero amount \((e-p)^2e\,\Delta(\beta/h)/4\) relative to the first exceptional zero. Thus the next stage is a regular active \(a\) with \(VA=0,\ V\ne0\). The same matched-coordinate projection puts \(V\mathcal D\) in \(hP_3\) after killing the accessory, and its four distinct early active zeros \(t,u,p,a\) force \(V\mathcal D=0\). Hence at the following position \((Y-a)VA=0\). It cannot be the second \(e\), because \(e\ne a\) and its normalized \(VA\)-read differs from the first. The exact first-six fixture of the honest inlet proof also forbids the next quiet match; it involved only the same fixed \(t,u,L\) data and evaluates the regular residual \(\mathcal R_3\) at every remaining fixed quiet label. We obtain the same first six retained positions \(t,u,p,\text{quiet }p,a,b\), with \(a,b\) the two remaining roots of \(\mathcal R_3\) after its old regular root.

The six lower-row independence and the [literal tail deletion](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-literal-tail/README.md) transfer unchanged: they use only those first six reads and the globally accessory-free matched \(r\mathcal D\), not the number of later exceptional peers or quiet raws. Independence kills all later retained taps of an earliest skipped raw before the seventh retained; there can be no later skipped raw by earliest choice, and \(bA=bY\) kills its terminal tap. Deletion would preserve every elementary weight. Thus physical18–12 are retained. The [second transport](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-second-transport-raw-eleven/README.md) also transfers: on the seventh read either the clock is a distinct regular active, the other true quiet fixed score, or the second \(e\). Each is different from \(a,b\), and \(VA_{12}\ne0\), including the second \(e\) by its changed ratio. The dimension-seven terminal-zero argument gives \(\Pi=(VA)\mathcal D=0\) on the whole original tableau.

**Raw physical11.** As in the raw-eleven proof, it must match physical12 and have a nonzero tap into that literal row. If 12 is regular active or quiet, the corresponding degree-three clock gate or quiet exit, and all 720 higher grade-six literal normalized replays of the [complete raw11 exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-raw-eleven-complete/README.md), apply unchanged. Indeed the first six normalized reads, remaining label fixtures, and regular/quiet weights at 12 and raw normalization at 11 coincide exactly; no earlier-exception honesty premise was used by those arithmetic maps.

If 12 is the second \(e\), use the existing raw match scalar equation (2) at \(x=e\). Write \(k=(VA)_{12}\) and write \(\Psi\) for the calibrated interpolation residual defined there. Compared with the first exceptional read at the same clock, \(V=VA=0\) there previously. The actual difference \(\Delta(\beta/h)\ne0\) gives
\[
 \frac{\Psi(e)}{k}=-4\frac{\phi(e)}{e(e-p)},\qquad
                \frac{M(e)V_{12}}{k}=\frac{4M(e)(e-p/2)}{e(e-p)}.
\]
Indeed the respective normalized differences in \(\Psi,V,VA\) are
\(-(e-p)\phi(e)\Delta(\beta/h)\), \((e-p)(e-p/2)\Delta(\beta/h)\), and \(e(e-p)^2\Delta(\beta/h)/4\). Hence the scalar gate has exactly the quiet-type expression, evaluated at \(e\) rather than at the other quiet clock. At split 653 all 60 fixtures in each exceptional orientation have nonzero residual, product \(423\) in both, with all old denominator and distinctness guards verified. Thus raw11 is impossible in this last status too.

**Retained physical11.** If 12 and 11 have different clocks, \(\Pi=0\) gives \(A_{12,11}=0\), so they are the same two unmatched receivers on the prior six donors as in the complete honest retained proof. Its adjusted quadratic relation \(Q_f(X)+\mu_f\Lambda_2(X)/\eta=0\) applies unchanged to a regular new receiver; the true quiet receiver fixes \(\mu_f\) exactly as before. If one receiver is the second \(e\), subtract its grade-six fitted equation divided by \(h\) from the first exceptional equation divided by \(h\). All old \(h\)-polynomials cancel at this same numerical clock, as do the \(h\)-components in the computed outputs. The nonzero ratio difference gives
\[
                   F_f(e)+\mu_f(e-p)\phi(e)/\eta=0 .
\]
Dividing by the earned \(e(e-p)^2\) therefore gives the **same adjusted quadratic at \(e\)**. Thus two distinct active receivers, one possibly this second \(e\), contradict the existing rank-three fixture; quiet/active unmatched contradicts the existing constant-gcd fixture. If 12 and 11 match clocks, they must be the regular active and honest quiet pair at the other fixed interior score. One \(e\) was already earlier, so neither an active repeat between these two nor a quiet match at \(e\) is possible. The existing matched affine determinant checks apply in both orientations using precisely the same first six data. This exhausts the genuine-quiet-first chart.

## 5. Exceptional contrast first: a short two-pair contradiction

Suppose the unequal exceptional repeat precedes any genuine quiet score. Use the paid contrast on its two physical \(e\)-peers, with zero \(h\)-read and nonzero \(\beta\)-read. The documented [matched-inlet argument](../erk12-nineteen-aligned-fifth-fibre-safe/README.md) yields exactly three strict successor coordinates in the retained comparison, with distinct active clocks \(t,u,p=e\). The true contrast can be used as the next comparison coordinate by a triangular same-clock change of basis, making it quiet scored. This does not alter \(t,u\) or the prior active at \(p\); it preserves exact lower advances and row purity, and commutes with \(Y\). We use no diagonally weighted feature products after this change. There are no further exceptional inputs: only the first exceptional remains active at \(p\), while the second was used to form the pseudo-quiet match. All later active ratios are regular.

The first four comparison positions have the exact true paid ratios and the same zero-inlet row \(V\) and affine \(Q\) as in the honest inlet proof. The first new recipient must be regular active \(a\): a genuine quiet score after the pseudo-quiet \(p\) would have nonzero \(VA\), forbidden by strictness. At \(a\), \(VA=0,\ V_a/h_a\ne0\). The polynomial \(\mathcal R_3=LX^2(X-p)+4P Q\) is nonzero and has roots \(t,u,a\), all regular distinct; thus it has no other root. The pseudo-quiet contrast has \(\mathcal D e_j=0\) and the true fourth primitive defect nonzero there, so the fifth accessory again has nonzero contrast read. The same four active zeros force \(V\mathcal D=0\). At the next retained recipient, \((Y-a)VA=0\); no new regular active root remains, so this must be a genuine quiet match at \(a\). This is an interior fixed clock: neither reflected zero nor the literal origin can be this early score, and no exceptional pseudo-score is still available. Also \(P(a)\ne0\) because its regular active mate has that denominator value nonzero.

Use now the paid regular ratios at \(t,u,a\), **not** a regular ratio at the exceptional \(p\). They give \(L=-P(t)/t^2\) and
\[
\begin{aligned}
 E_0&=-P(t)u(p-2u)-tP(u)(2t-p)=0,\\
 E_2&=-P(t)a^2(a-p)(p-2u)
            +tP(a)[tpu+((t-p)(p-2u)-pu)a]=0 .
\end{aligned}
\]
Write \(F_0=E_0/(t-u),\ F_2=E_2/(t-a)\), both exact polynomial factorizations with nonzero removed differences. Their affine-in-\(u\) resultant is
\[
       t\,[ap^2-apS+2aR-pR]\,[D t+R(p-2a)],\qquad D=-ap+2aS-2R .
\]
At the same split 653 place the products of \(p-2a\) over the 20 ordered interior pairs, and of the middle scalar factor over all 120 appropriate fixed tuples (allowing reflected 1 as a denominator root), are \(10,579\ne0\). Thus \(D\ne0\) and the only possible \(t=-R(p-2a)/D\). At this value the **exact** identity is
\[
                              D F_2=-p^2R(u-a)P(a)\ne0 .
\]
This contradicts \(F_2=0\) and requires no third quiet score or reconstruction of later taps. It completes the contrast-first case.

Together the two \(S_3\) cases close every nonhonest shared fibre and the earlier theorem closes every honest one.

## Replay

Exact current split fixtures and symbolic determinants, including the repeat-\(e\) raw clock and the exceptional contrast pair. Cold replay 0.549 s. The original byte-identical higher-stage replays are pinned prerequisites.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
