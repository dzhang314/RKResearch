# Complete eight-label corefree zero-pool obstruction for both remaining full-eleven double gains

**Theorem.** There is no original real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with rank tuple
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})\in
       \{(13,15,16,18,19,20),(13,15,17,18,19,20)\}
\]
whose reverse invariant core is zero and whose genuine escaping reverse head \(q\) has eight actual numerical support labels and zero numerical pool at every label. No \(C(2)\) premise, physical pair/triple allocation, forward invariant-mask rank, or ordinary-sign restriction is imposed.

The proof in fact uses only the original terminal mark, \(e_6=13,e_7=15\), and the actual cyclic high reverse bands
\[
                M_6=q\mathcal P_4,\quad M_7^0=q\mathcal P_5,
\]
so it gives the same eight-label exclusion for the two already closed other double placements. The genuine lower \(M_3,M_4,M_5\) bands, which differ across these placements, are not used. The remaining nine-label and live-pool cases and nonzero reverse core are separate; no unrestricted DIRK14 stage-count increase follows from this theorem alone.

## 1. Derive the common high forward flag without a presumed origin

Use the [remaining reverse ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md). Grades are rooted order minus one. In original forward coordinates \(C=\operatorname{diag}(\mathbf c)\), \(M_j=\operatorname{Ann}E_{13-j}\). Here the genuine terminal has \(b_s\ne0,c_s=1,Ae_s=0,\ e_s\in E_7\setminus E_6\), and all of \(F_6\) is terminal-zero by the actual grade-\((6,7)\) product pairing. With \(f_j=\dim F_j\) the actual pure ranks, the true scalar separation gives \(f_6=6,\ f_7=7+\delta\) for some \(\delta\in\{0,1\}\); if \(\delta=1\) the shifted Legendre vector \(L_7(\mathbf c)\) belongs to \(F_7\) and is nonzero at the terminal. The symbol \(\mathcal P_j\) denotes real polynomials of degree at most \(j\) evaluated at the indicated clock, and \(\mathcal P_{-1}=0\).

Let \(G_7=F_6+CF_6\). The grade-six three-detector argument excludes invariant \(F_6\): projection along an invariant pure space preserves the ordinary scalar moments by its localized ordinary-zero sums, and every degree-six primitive error after such projection would have rank at most \(f_7-f_6\le2\). In the projected array the family
\[
                p=x(x-a)(x-b)(x-t)P,\qquad\deg P\le2 ,
\]
on the first three distinct nonzero scalar-base debut labels \(a,b,t\), has zero inputs and outputs through the third debut and three independent scalar primitive values. The independence is the four-double-root test for \(Jp\) in degree at most seven, \(Jp(x)=\int_0^x p\). There are enough distinct base-live labels by the true scalar moment positivity. Thus \(\dim G_7\ge7\). It is terminal-zero, so in the \(\delta=1\) allocation it cannot use the extra \(L_7\)-line; in either case
\[
                    \dim G_7=7,\qquad
       F_7=G_7+\delta\mathbb RL_7(\mathbf c),\quad
       E_7=\mathcal P_7(\mathbf c)+G_7 .
\tag{1}
\]
The last displayed sum is direct by \(\dim E_7=15\); scalar evaluation on \(\mathcal P_7\) is injective as well.

Also \(G_7\) is not invariant. Otherwise project along it and impose the one homogeneous cut that the omitted degree-six scalar component lies in \(F_6\subset G_7\). The nonzero input family in the preceding three-detector argument then still has dimension at least two and two independent primitive evaluations. Its projected primitive error lies in the at most one-dimensional extra scalar line \(\delta\mathbb R\beta L_7\), where \(\beta\) is the projected scalar base. This is impossible. This re-earns both needed one-exit conditions rather than importing a lower signed grade.

Let \(U\) be the maximal \(C\)-invariant subspace of \(F_6\), \(z=\dim U\). The real symmetric one-exit normal form gives a genuine head \(h\), locally Euclidean-orthogonal to \(U\), with
\[
 F_6=U+h\mathcal P_{5-z},\qquad G_7=U+h\mathcal P_{6-z},
                   \qquad F_j\subset U+h\mathcal P_{j-1-z}\quad(j\le6).
\tag{2}
\]
The lower caps follow from the successive actual clock advances and comparison with the independent powers of this single head, including its next exiting power. Projection along \(U\subset F_6\) gives numerical degree-six error rank at most \(7+\delta-z\), so the same three-detector test makes \(z\le4+\delta\).

For completeness \(z=5\) is impossible, even if \(\delta=1\). In that case \(F_5\subset U\) by (2), and \(\dim F_5\ge4\): \(\delta=1\) excludes \(C(2)\) (a literal zero row would contradict \(L_7(0)\ne0\)), so \(f_3\ge2\) and the strict lower pure increases give the bound. Project along \(U\), with numerical \(T=\pi AE\), scalar base \(\beta=\pi\mathbf1\), head \(g=\pi h\) and omitted projection \(Q_*=I-E\pi\). The genuine scalar moments transfer because \(b\) annihilates every localized element of \(U\).

If no base-live zero precedes the third distinct nonzero base-live debut, use the three-dimensional degree-five family \(V_3\mathcal P_2\) on the hull \(V_3\) of those three clocks. Impose the single cut \(Q_*p(\mathbf c)\in F_5\). The at least two remaining inputs vanish through that debut, their primitive read is injective by the single-origin/three-double-root test (degree at most six), but their projected error belongs to the one head line \(F_6/U\). If a base-live zero is already in the prefix, instead use the full degree-six family \(xV_3\mathcal P_2\) and the full \(F_6\) refund. The three independent primitive reads would lie in \(g\mathcal P_1+\delta\mathbb R\beta L_7\), subject to its zero value at that base-live origin. This evaluation is nonzero on the ambient extra scalar line because \(\beta L_7(0)\ne0\), leaving error rank at most two. Either contradiction excludes \(z=5\). These are exactly the width-independent rank-five tests in §2 of the [adjacent non-C(2) rank dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-rank-dispatch/README.md); their true inputs have been re-earned here without its live-pool premise.

Thus \(z\le4\).

## 2. Eight zero-pooled labels force exactly four invariant directions

The actual characterization for any localized terminal-zero column \(u\) is
\[
                           u\in U\iff b\odot u=0,\quad q^{\mathsf T}u=0 .
\tag{3}
\]
To justify it, a localized \(u\in U\) has \(b\odot u\in M_6=q\mathcal P_4\) localized at one clock, so its multiplier vanishes on the other seven or more supported labels; thus \(b\odot u=0\). The signed pair vanishes by the actual \(q\perp E_7\). Conversely such a column annihilates \(M_7^0=q\mathcal P_5\), so lies in the actual \(E_6+\mathbb R e_s\). Write \(u=p(\mathbf c)+f+\alpha e_s\), \(\deg p\le6,\ f\in F_6\). Pair with \(b(1-c)p(c)\). The true order budget through degree thirteen, the pure \(F_6\) pairing, and the terminal factor give \(\int_0^1(1-x)p(x)^2\,dx=0\) since \(bu=0\), so \(p=0\). The terminal zero then gives \(\alpha=0\). Localization now puts \(u\) in \(U\). In particular every literal terminal-zero joint-zero coordinate belongs to \(U\).

At each of the eight actual dirty numerical labels \(\xi\), the localized signed head sum \([qh]_\xi\) is nonzero. Indeed the actual local \(E_7\) trace is full: a localized covector there in \(M_6=q\mathcal P_4\) would have too many other supported labels on which its multiplier vanishes. If the nonzero localized raw \(q\)-row had \([qh]_\xi=0\), it would kill this full local trace by (1)–(2), because its numerical unit pool is zero by premise and it kills every localized \(U\). Contradiction.

Write the true terminal scalar representation
\[
                         e_s=H_s(\mathbf c)+u_s+hS(C),
           \quad \deg H_s\le7,\quad H_s(1)=1,\quad
                         u_s\in U,\quad \deg S\le6-z .
\]
Both pure terminal-zero parts are paid by (1)–(2); no weighted pencil or forward origin is presumed. Pairing with each localized \(q\)-row gives \(S(\xi)[qh]_\xi=0\). Eight distinct labels and \(\deg S\le6\) force \(S=0\).

It follows further that \(\deg H_s=7\). If its degree were at most six, apply \(C-I\) to the true equality \(e_s=H_s(\mathbf c)+u_s\). The resulting \((x-1)H_s(x)\) of degree at most seven would evaluate into \(U\subset G_7\), because \(U\) is invariant. Directness and scalar injectivity from (1) would make \((x-1)H_s(x)\) identically zero, impossible as \(H_s(1)=1\).

Hence \((C-I)e_s=0\) reduces all scalar clock powers beyond degree seven into the lower scalar powers and \(U\). For each \(j=0,\ldots,5\), the actual numerical clock closure \(B_{7+j}=\sum_{a=0}^j C^a E_7\), not asserted to equal a higher rooted grade, therefore satisfies
\[
                        B_{7+j}=\mathcal P_7(\mathbf c)+U+
                                                   h\mathcal P_{6-z+j}.
\]
Its annihilator, by \(M_6=q\mathcal P_4\), is \(q\mathcal P_{4-j}\): requiring each \(C^a\) multiple to remain in \(q\mathcal P_4\) successively lowers the degree bound by one on the eight distinct supported labels. In particular \(B_{12}=\mathbb R^{20}\). The displayed spanning dimension is exactly at most \(8+z+(12-z)=20\), so every head power through degree \(11-z\) is independent. At least \(12-z\) numerical labels carry a nonzero head. Each such label is dirty: if \(h_i\ne0,q_i=0\), the actual \(bh\in M_6\) forces \(b_i=0\); its terminal-zero coordinate axis would be in \(U\) by (3), contrary to orthogonality. The terminal itself is head-zero. Thus \(8\ge12-z\), so \(z\ge4\). Combining with the prior cap gives
\[
                z=4,\quad F_6=U+h\mathcal P_1,\quad
               G_7=U+h\mathcal P_2,\quad F_4\subset U,\quad
                                  F_5\subset U+\mathbb Rh .
\tag{4}
\]
This uses only the high bands, rather than any particular pointwise low product from the adjacent double gain.

## 3. Full fifth refund, including every non-C(2) case

If \(F_4\) is invariant, its actual outgoing pure increase is at least two: projection along \(F_4\) and the degree-four family \(x(x-a)(x-b)\mathcal P_1\) at its first two distinct nonzero numerical base-live debuts make the primitive read rank two, while the error has rank at most \(f_5-f_4\) by the actual \(AF_4\subset F_5\). This is the true two-debut detector, independent of \(C(2)\).

If \(C(2)\) fails, then \(f_3\ge2\), \(f_4\ge3\) and \(f_5\ge4\). By (4), \(f_4\le4\), \(f_5\le5\). Equality \(f_4=4\) would give invariant \(F_4=U\) and \(f_5\ge6\), contradiction. Thus \(f_4=3\). If \(f_5=4\), the same two-debut detector makes \(F_4\) noninvariant, so \(F_4+CF_4\subset F_5\) fills \(U\); if \(f_5=5\), equality in its cap gives \(F_5=U+\mathbb Rh\). In both cases the full refund \(U\subset F_5\) is genuine.

In fact every \(U\subset F_5\) case, with or without \(C(2)\), is impossible by one common numerical argument. Project causally along the actual \(U\) inside each clock at its earliest independent pivots, with \(\pi,E,Q_*=I-E\pi\) as above. Then \(T=\pi AE\) is lower triangular and the scalar moments transfer to base \(\beta=\pi\mathbf1\) and covector \(bE\). The local \(E_7\) trace is full by the earlier supported-label argument, hence the projected local trace is spanned by \(\beta,g\), \(g=\pi h\). At any label at most two retained pairs are independent; a zero base has nonzero head, and two nonzero-base peers have unequal heads when their bases are normalized to one by diagonal similarity. There are at least five distinct nonzero base-live labels by positive exact quadrature.

The genuine full fifth and sixth advances, including the omitted correction \(-\pi A Q_*\) in the projected \(F_6\) since \(U\subset F_5\), give exactly
\[
\begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal P_1 &&(\deg p\le5),\\
 T(\beta p)-\beta Jp&\in g\mathcal P_2+\delta\mathbb R\beta L_7 &&(\deg p\le6),\\
 Tg,\ T(Cg)&\in g\mathcal P_2+\delta\mathbb R\beta L_7 .
\end{aligned}
\tag{5}
\]
The marked inputs \(h,Ch\) are genuine grade-six vectors by (4). These laws and the local trace/causal/moment facts are precisely the numerical input of §3 of the [adjacent non-C(2) zero-pool completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md). Its proof only uses (5), not any previous low-product classification in that packet:

* The family \(V_3\mathcal P_2\) forces a base-live zero before the third distinct nonzero proper base-live debut.
* The family \(xV_3\mathcal P_1\) rules out zero-base residuals and completed repeats throughout that prefix, and forces the zero-row head there to be zero.
* At this actual numerical origin the scalar Vandermonde of the earlier at most two nonzero labels and its own zero label makes the entire row zero. Its evaluation now kills the possible scalar \(L_7\) extra in every law of (5).

Moving that numerical zero row to first preserves lower triangularity and all the paid laws, so the full-affine array obstruction in the pinned completion applies. It allows an arbitrary number of later interposed residuals or repeated pairs; no original forward zero is assumed for this part. Thus (5) is impossible and every full-refund case, including **every non-\(C(2)\) chart**, is excluded.

## 4. The remaining C(2) allocation has the exact fixed-grid single-cut bank

It remains \(C(2)\) with \(U\not\subset F_5\). The cap (4) forces \(f_4=2\): if \(f_4=4\), invariant \(F_4=U\) gives forbidden \(f_5\ge6\); if \(f_4=3\) and invariant, the two-debut gain gives \(f_5\ge5\), refunding \(U\), and if noninvariant its clock advance already fills \(U\subset F_5\). Thus \(f_4=2,\ f_5\in\{3,4\}\). If \(F_4\) is invariant then \(f_5=4\) and its moving cap at most one makes \(\dim(F_5\cap U)=3\). If noninvariant, \(F_4+CF_4\subset U\cap F_5\) has dimension at least three, and missing \(U\) bounds the intersection by three. Therefore in all remaining cases
\[
                               \dim(F_5\cap U)=3 .
\tag{6}
\]
This derives precisely the missing restriction, rather than transferring the adjacent placement's particular lower-product census.

Under \(C(2)\) the original literal first row is zero at clock zero, so \(\delta=0\). The actual terminal \(e_s=H_s(\mathbf c)+u_s\) from §2 now anchors \(H_s(0)=0,H_s(1)=1\). Its ordinary pairing with \((1-x)\mathcal P_5\) vanishes, by the true order budget and pure \(u_s\); factoring \(x\) gives the degree-six weighted orthogonal polynomial for \(x(1-x)dx\). Consequently the genuine scalar is the fixed \(G=xD,\ D=L_7'/56\) normalized by \(G(1)=1\). Since \(b\odot u_s=0\) pointwise by (3), every nonterminal ordinary weight outside the seven roots of \(G\) is zero individually, including nonterminal copies at clock one. The exact ordinary moments give the positive eight-node Lobatto pooled rule on those seven roots and the literal terminal. This follows by the usual squared-cardinal tests of degree at most thirteen; in particular all six proper roots have nonzero pooled mass.

At any numerical clock outside the seven nonterminal grid labels, every nonterminal ordinary weight is zero, and its whole nonterminal unit indicator annihilates localized \(q\) because the premises give zero numerical \(q\)-pools and \(q_s=0\). By (3) that indicator belongs to \(U\). Thus after the causal projection along \(U\), every retained nonterminal base-live label lies on the seven-node nonterminal grid. The terminal is separate and at one; each proper grid label supplies a retained base-live member by its nonzero ordinary pool, and it occurs before the literal terminal. The literal forward origin is retained with base one and head zero because all \(F_6\) vectors vanish there. Its numerical row is zero by lower triangularity and the actual first row. The first five distinct nonzero retained base-live labels are therefore proper fixed roots of \(D\), no matter what zero-base residuals or repeats intervene.

The true numerical scalar/marked bank is
\[
 T(\beta p)-\beta Jp\in g\mathcal P_2\quad(\deg p\le6),\qquad
                                      Tg,T(Cg)\in g\mathcal P_2 .
\]
For a degree-five scalar input, the one condition \(Q_*p(\mathbf c)\in F_5\) is a homogeneous linear cut by (6). On that cut the first primitive error is \(g\mathcal P_1\), and the actual commutator \((CT-TC-T^2)(\beta p)\) belongs to \(g\mathcal P_2\), using the first affine correction and the full degree-six and marked laws and \(xJ-Jx=J^2\). The projected local trace again has at most two independent pairs and the same normalized-base properties as in §3.

These are exactly every numbered numerical and mesh premise in §1 of the [adjacent eight-label C(2) completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-eight-zero-c2-complete/README.md). Its §§2–3 require only those facts:
* three primitive detectors force the first three proper debuts uninterrupted and head-live;
* the full quadratic scalar/marked laws exclude an explicit fourth (including every interposed residual and repeat);
* the actual arbitrary homogeneous cut then forces the fifth distinct proper diagonal zero and the two primitive evaluations of \(xV_4,x^2V_4\) into affine/quadratic multiplier bands on the first five fixed proper labels.

The resulting fixed five-column determinant is nonzero at all thirty ordered choices of omitted and last proper roots, as checked by the two exact products in that endpoint. In particular no specific omitted-clock evaluation was needed for the actual cut. This contradicts the surviving C(2) single-cut bank, completing the eight-label exclusion for both remaining double gains. No lower adjoint band, raw pair multiplicity pattern, or ordinary coupling premise from the adjacent placement is imported.

## Replay

The manifests pin the original high-band and the exact numerical affine/single-cut endpoints. Their already independently checked arithmetic is reused without a new solver or duplicating scripts. The full eight-label exclusion is a mathematical proof for the actual original tableau, not an independent whole-tableau Lean theorem or an unrestricted stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
