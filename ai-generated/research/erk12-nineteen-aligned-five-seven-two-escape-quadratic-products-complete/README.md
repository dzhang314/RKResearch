# Both quadratic products vanish in the aligned multiclock two-escape ERK12 chart

**Theorem.** Let a real strict ordinary order-twelve nineteen-stage tableau have actual alignment \(bA=b(I-C)\), the true pure ranks \((f_5,f_6)=(5,7)\), full spread \(F_6=F_5+CF_5\), and the two-escape flag
\[
        W=L_5=\operatorname{Ann}E_6,\qquad \dim(W+WC)=7.
\]
If its genuine second adjoint \(h=2b(I-C)A-b(I-C)^2\) has more than one active numerical clock, then the actual quadratic defect \(d=Ac-c^{\odot2}/2\) satisfies
\[
                            Bd=0,\qquad h\odot d=0,\qquad
                         B=\operatorname{diag}(b).
\]
There is no restriction on individual weight signs or raw placement. In particular any noncore quadratic in this chart has precisely the six literal raw, \(h\)-silent slots of the [two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md). This is not a full multiclock or width-nineteen exclusion; the one-clock \(h\) and other rank geometries remain separate. The unrestricted real ERK12 interval remains **19–20**. This is a written exact proof using a compact previously sealed algebraic certificate, not a native Lean proof.

Use grade equal to rooted size minus one, \(Y=I-C\), and \(P_j=\mathbb R[X]_{\le j}\).

## 1. The genuine nonzero second product fixes the active fit

By the [complete living-quadratic exclusion](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-complete/README.md), \(Bd=0\). If the quadratic lies in the maximal invariant part \(U\) of \(F_6\), the [actual structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#3-true-ordinary-and-second-adjoint-products) already gives \(h\odot d=0\). Assume henceforth the genuine noncore quadratic and suppose \(h\odot d\ne0\). Its active labels number at least six, and the true spaces and uniform fit are
\[
 \begin{gathered}
 F_3=dP_1(C),\quad F_4=dP_2(C),\quad
 F_5=dP_3(C)\oplus\mathbb Rw,\quad F_6=dP_4(C)\oplus wP_1(C),\\
 E_7=P_7(c)+dP_5(C)+wP_2(C)=\operatorname{Ann}(hP_2(C)),\\
 W=hP_3(C)\oplus\mathbb R\sigma,\quad K=0,\qquad
 d_i\ne0\Longrightarrow d_i=P(c_i) ,
 \end{gathered}
\]
where \(K\) is the maximal invariant part of \(W\), and \(\deg P=1\) or 2, \(P(0)\ne0\). Also \(h\odot d=hG(c)\) for \(G\in P_2\) by the genuine grade-four annihilator. Initially \(h\) has at least five active labels. Since \(G\ne0\), at least three such labels have nonzero \(G\); their active \(d\)-values are nonzero and therefore equal \(P(c)\). The equality of the two degree-at-most-two polynomials at three distinct labels gives
\[
                                  G=P .
\]
Thus on every original \(h\)-active physical site, \(d_i=P(c_i)\), including the value zero at roots of \(P\). All active sites off the roots of \(P\) are dirty and therefore raw by \(Bd=0\). In particular there can be at most two distinct numerical labels with both \(h_i\ne0\) and \(\beta_i=(bY)_i\ne0\).

In fact \(h\) has at least six active numerical labels. If it had exactly five, its ten genuine scalar zero moments through degree nine force every pool at those five labels to vanish. Each label then has at least two actual active peers. It has at most two: their \(E_6\)-features are \(1,d,w\), and \(d=P(c)\) has one common value on the active peers. Full local \(E_6\) rank (since \(K=0\)) requires the two \(w\)-values to differ. The \(E_7\)-projection onto these ten active peers would therefore have rank \(5+3=8\), using the five clock means and the three independent \(wP_2\) pair contrasts. The exact annihilator \(hP_2\) instead makes that active rank \(10-3=7\). Contradiction. There are consequently at least four distinct labels of active raw sites off roots of \(P\).

## 2. A common reverse-prefix necessity using at most two scored active labels

The following use of the genuine reverse comparison applies both when \(Bw=0\) and when \(Bw\ne0\). Use the original \(\beta=bY=bA\), with first weighted density \(X\,dX\) at reflected clock \(X=Y\). The true lower weighted differences through costs one, two and three lie in \(hP_0,hP_1,hP_2\); all final cost-four defects lie in \(W\). Follow the [paid matched-inlet proof](../erk12-nineteen-aligned-fifth-fibre-safe/README.md): remove zero \(\beta,h\) sites, normalize, and fold equal-ratio active repeats. Every earlier state through weighted cost three and the final cost-four restrictions are exact. If its first failure is an unequal-ratio active repeat, the same-clock basis change of the comparison makes the contrast a quiet scored axis. Both operations preserve the numerical labels with nonzero ratios at retained \(h\)-active peers. In particular, all nonroot-\(P\) active sites retain zero \(\beta/h\); a contrast of unequal active ratios can occur only at a root of the reflected \(P\). The scalar moments are transported, not asserted as full tableau order after folding.

The necessity part of the matched-inlet proof supplies the final three distinct active clock labels \(t,u,p\) (in reverse comparison chronology) and the next quiet score at the same nonunit \(p\). Its first three active ratios are the genuine cardinal formulas of the [calibrated comparison](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#1-the-fixed-living-quiet-labels-and-a-genuine-matched-reverse-inlet):
\[
 \frac{\beta_t}{h_t}=-1/t,\qquad
 \frac{\beta_u}{h_u}=\frac{2t-p}{t(p-2u)},\qquad
 \frac{\beta_p}{h_p}=\frac{3p^2-4p(u+t)+6ut}{tp(p-2u)} .
                                                               \tag{1}
\]
All \(p,t,p-2u\ne0\) are true guards, and \(t,u,p\) are distinct. The \(u\)-clock may initially be zero. The common-pole weighted row
\[
 V=(X-p)[\beta(X-p/2)+h(1-p/(2t))]
\]
vanishes on these four positions and has exact genuine advance
\[
 VA=(X-p)[\beta X(X-p)/4+hQ(X)],\qquad
 4t(p-2u)Q(X)=tpu+[(t-p)(p-2u)-pu]X.                         \tag{2}
\]
As in the actual [initial calibrated comparison](../erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic), this depends only on the lower states and not on localization of the fifth accessory. In particular \(Q(t)=(t-p)/4\ne0,\ Q(u)=-(\beta_u/h_u)u(u-p)/4\).

All repeats before the first new active label have zero \(V,VA\): at \(p\) the common factor gives zero \(V\); at an old active nonpole nonunit clock strict \(VA=0\) fixes the same \(\beta/h\) as the calibrated earlier peer; a repeated unit has \(\beta=0\), and if \(u=0\) the same ratio formula forces \(p=2t\), making \(V=0\) there. A quiet score at a nonpole cannot have zero \(VA\) by (2), so it cannot occur while earlier \(V\)-reads are all zero. Thus at the first new active label \(a\notin\{t,u,p\}\), \(VA=0\) by strictness. It exists (at least six original active labels, preserved under equal-ratio folds and the contrast), and is nonzero since \(a=0\) in (2) would force \(Q(0)=0\) and hence \(u=0\), a repeat. Its genuine ratio and nonzero read are
\[
   \frac{\beta_a}{h_a}=-\frac{4Q(a)}{a(a-p)},\qquad
              V_a/h_a=\frac{p^2(a-t)(a-u)}{2at(p-2u)}\ne0 .   \tag{3}
\]

The middle calibrated ratio in (1) cannot be zero. Otherwise \(p=2t\), and the numerator of the \(p\)-ratio becomes \(2t(2t-u)\ne0\). Also \(Q(u)=0\) while \(Q(t)=-t/4\ne0\), so \(Q(a)\ne0\). By (1),(3) the three distinct active labels \(t,p,a\) would all have nonzero \(\beta/h\), impossible at at most two roots of \(P\).

It follows that \(t,u\) both have nonzero active ratios, so both are distinct nonzero roots of the reflected fit \(\widehat P(X)=P(1-X)\), which must be quadratic. In particular \(P(1)\ne0\). Because \(p,a\) differ from both \(t,u\), they are nonroot-\(\widehat P\) active labels with zero active ratios. The matched inlet at \(p\) cannot be an unequal-ratio active repeat at that nonroot, whose raw ratios are all zero. It must be a literal quiet ordinary score at \(p\). Its original physical living status and nonunit reflected clock have therefore been earned. The formulas give
\[
        3p^2-4p(t+u)+6tu=0,\qquad Q(a)=0.                   \tag{4}
\]
These conclusions did not require any nonzero \(Bw\) or a localized accessory.

## 3. If \(Bw=0\), the fixed primitive gate is already violated

Here all of \(F_6\) is raw. The genuine terminal marker \(F(c)-e_{19}\in F_6,\ F(X)=XD_5(X)\), with \(b_{19}=1/42,\ c_{19}=1\), puts every living nonterminal stage at one of the fixed labels \(0\) or \(Z(D_5)\). The fixed scalar rule requires nonzero pooled weights on all seven distinct labels \(0,1,Z(D_5)\) (as established by the positive Lobatto rule in the structure theorem). Moreover two living peers at any one clock would have identical \(E_6\)-reads (all pure reads are zero), contrary to \(K=0\). Thus each fixed label has exactly one living site. The literal origin must be that unique living zero-clock site, since otherwise its all-zero pure reads would duplicate the live zero-clock peer.

The scored \(t,u\) in §2 are genuinely unchanged original active ratios at living sites of the two different root labels of \(\widehat P\) (the matched contrast has been ruled out). The actual quiet \(p\) is also living. These three reflected clocks cannot be zero (their scores are nonzero) or the literal origin's reflected 1 (they occur in the first four reverse positions, with further distinct active labels still later in reverse order). They are therefore three distinct roots of \(D_5\) by reflection, including \(t,u\) as both roots of \(\widehat P\). But the first equation of (4) is exactly \(J[X\widehat P](p)=0\) after clearing the harmless nonzero scale and \(p^2\). The complete fixed primitive gate in the [structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#7-exact-scalar-gates) excludes this. Hence \(Bw=0\) is impossible under the supposed nonzero \(h\odot d\).

## 4. If \(Bw\ne0\), the actual raw plane and endpoint head are rigid

The genuine product \(BF_5\subset W\) gives \(Bw\in W\) (rows and columns identified by transpose). If this nonzero row belonged to \(hP_3\), its polynomial multiplier would vanish at the at least four raw active nonroot labels of §1, forcing the degree-at-most-three polynomial zero. Hence we can take the fifth accessory to be \(Bw\): \(W=hP_3\oplus\mathbb R Bw\). A nonzero \(Bw\in W\) sees at least two numerical clocks since a single-clock row would be in \(K=0\). Thus its two marks are independent and
\[
                     F_6\cap\ker B=dP_4(C).                  \tag{5}
\]

Let \(Z_0\) be the full coordinate plane of original nonorigin raw stages. As in the structure theorem, \(E_6\cap Z_0=F_6\cap Z_0\): an anchored model of any such vector has zero scalar moments through five by zero ordinary weights, and the positive \(X\,dX\) Gram forces its zero model. The restriction of \(W\) to this plane is \(h|_{Z_0}P_3(C)\), since \(Bw\) vanishes there. There is no nonzero clock-local vector in \(dP_4(C)\): since \(d\) has at least six distinct active labels, a polynomial multiplier of degree at most four isolating one would have at least five other roots. Consequently every nonorigin raw coordinate has \(h_i\ne0\), for otherwise its literal axis belongs to \(E_6\cap Z_0=dP_4\), a local vector. Also no two nonorigin raw sites can have the same clock: their \(h\)-neutral local contrast would annihilate \(W|_{Z_0}\), likewise contradicting (5).

There are at least six nonorigin raw coordinates from the active \(d\)-labels. Hence the restriction of \(W\) to the distinct \(h\)-active raw labels has rank four. Equation (5) and the exact local anchored Gram now give
\[
                             |Z_0|-4=5,\qquad |Z_0|=9 .
\]
All these raw stages must be dirty. If a raw \(i\in Z_0\) had \(d_i=0\), its coordinate row would annihilate \(dP_4=E_6\cap Z_0\), implying it belongs to \(h|_{Z_0}P_3(C)\); a degree-three multiplier cannot isolate one of the nine distinct active raw labels. This contradicts its nonzero coordinate read.

The origin has \(h_1=0\) from the exact \(h\odot d=hP(c)\), \(P(0)\ne0,\ d_1=0\), and \((Bw)_1=0\) from pure anchoring. Hence \(e_1\in E_6\) by the full annihilator. The original [terminal alias proof used in §5 of the structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#5-multiclock-nonzero-bd-the-five-dimensional-ordinary-image) now gives its scalar model \(-(1-X)D_5(X)\) and \(b_1=1/42\). That specific argument used only \(e_1\in E_6\), the genuine origin and terminal anchors, and the paid alias space, not injectivity of \(B\). Its ensuing grade-five marker
\[
                         m=D_5(c)+e_1-e_{19}\in F_5
\]
is therefore also genuine. In particular the original origin is living, so there are precisely nine raw sites total, all dirty, \(h\)-active and distinct.

We must have \(m\notin dP_3\). Otherwise the nine distinct dirty labels give the polynomial identity \(D_5=P R_3\) by the marker. Every living nonendpoint (all are clean since \(Bd=0\)) lies at a root of \(D_5\). The genuine input \(C(P(c)-d)\) is zero on every dirty raw and nonzero somewhere by its scalar model. At its first nonzero read, a living clean stage, the primitive \(J(XP)\) has zero value by strictness and \(F_4=dP_2\). Its clock is a fixed root or endpoint and is nonzero with \(P\ne0\), contradicting the fixed primitive gate. Thus set \(w=m\) as genuine fifth head, and \(W=hP_3+\mathbb R Bm\).

The nine raw labels have nonzero \(h\)-pools: they are singleton raw labels and at nonroots of \(P\), so there cannot be a living \(h\)-active peer there. The true zero scalar moments of \(h\) through nine require at least eleven nonzero pooled labels. Additional \(h\)-active living labels are only the two roots of \(P\). Since the endpoints are \(h\)-silent, two living active peers at a common root would both have \(d=0,m=D_5(c)\), identical \(E_6\)-reads, contrary to \(K=0\). Thus there are exactly two additional \(h\)-active living sites, each singleton at its two distinct roots of \(P\). The active set \(H\) comprises eleven physical sites at distinct clocks, nine raw dirty and two living clean at roots of \(P\). Its complement consists of eight quiet living, including the literal endpoints. The fit \(P\) is quadratic. By §2 its reflected roots are nonzero too, i.e. \(P(1)\ne0\).

## 5. Exact scalar quiet spaces transfer without invertibility of \(B\)

On all eleven \(H\)-sites \(d=P(c)\) and \(m=D_5(c)\), including the two clean roots (neither is a physical endpoint). Consequently the same polynomial projection proof as in the [all-living paired theorem, quiet section](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-five-paired/README.md#2-the-exact-quiet-numerical-and-scalar-spaces) gives, for \(v=P(c)-d\),
\[
 E_6\cap\mathbb R^S=vP_4(C)+\langle e_1,e_{19}\rangle,\qquad
 E_7\cap\mathbb R^S=vP_5(C)+\langle e_1,e_{19}\rangle=\mathbb R^S .
\]
Indeed the scalar relation of any quiet-supported representation vanishes at eleven distinct clocks, with degree at most six or seven, so is a genuine polynomial identity. As there, the six nonendpoint S-sites have distinct clocks with \(P(c_i)\ne0\); pairing with \(Bm\in W\) and using Vandermonde gives \(D_5(c_i)\ne0\) at all six. There is no assumption of invertible \(B\) here: all individual \(b_i\) on these quiet sites are nonzero, which suffices for that argument.

Also the active sum \(b_i P(c_i)\) is zero **pointwise** on \(H\): every raw has zero \(b_i\), and the two living active sites have \(P(c_i)=0\). The exact scalar moments therefore give the same quiet signed rule for \(P\) through degree nine. Subtracting the two literal fixed endpoint contributions, the six nonendpoint quiet nodes satisfy
\[
   \sum_{i\in S^\circ} b_iP(c_i)f(c_i)
         =\sum_{\xi\in Z(D_5)}\bar b_\xi P(\xi)f(\xi),
                     \qquad f\in P_9 .                     \tag{6}
\]
Here \(\bar b_\xi>0\) are the five fixed interior Lobatto weights. This also proves \(P\) coprime to \(D_5\) by the exact quiet-hull test in the cited theorem. The proof only uses the known fixed rule, these quiet clocks and true ordinary scalar moments, not the vanished \(Bd\) branch of its former application.

## 6. The genuine reverse pair has exactly the same scalar equations as before

Now the eleven active \(H\)-clocks are singleton. The comparison in §2 involves no active folds. Before the first new label \(a\), there is no additional quiet score at the old \(p\), since the nonendpoint quiet clocks are distinct and the physical origin is the very last reverse row. Thus its actual first five retained rows are \(t,u,p,\mathrm{quiet}\ p,a\). Here \(t,u\) are the sole scored active roots of \(\widehat P\) and \(p,a\) are raw active nonroots of the fit.

The true \(V{\cal D}=0\) for \({\cal D}=AY-YA-A^2\) follows precisely as in the earlier [two matched reverse proof](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#2-a-second-matched-quiet-score-is-forced-before-any-further-active-clock): at the matched quiet coordinate \(j\), \({\cal D}e_j=0\), \(h_j=0\), and its genuine fourth residual is nonzero so the fifth accessory has nonzero read there. This removes the accessory coefficient of \(V{\cal D}\). Its four degree-three multiplier roots \(t,u,p,a\) give the global zero row in this paid comparison.

At the next retained row after \(a\), the only preceding nonzero \(V\) is at \(a\) and all preceding \(VA\) vanish. Thus \((X_i-a)(VA)_i=0\). A new active row cannot occur: its score would be zero because both living active roots were already used, and its zero \(VA\) in (2) would require \(Q(X_i)=0\). The genuine nonzero affine \(Q\) has its root exactly at \(a\) by (4), a forbidden new clock. Hence the next row is a quiet score at the same \(a\) (off-\(a\) scores contradict (2)); the two quiet rows are distinct nonendpoint S-sites since other active rows remain. Their physical pair gives the same accessory marker equation as in the [two-sided paid proof](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-five-paired/README.md#4-a-two-sided-matched-prefix-and-the-additional-marker-relation):
\[
                   p^5D_5(a)=a^3(6a^2-15pa+10p^2)D_5(p).
\]
This application uses only the exact \(V,T,VA,TA\) identities, \(V{\cal D}=0\), and \((Bm)_i=-b_iD_5(Y_i)\) at these nonendpoint quiet scores. It does not use the previously nonzero \(\beta/h=LX/P(X)\) on active sites, which is **not** true in this chart.

Write the monic reflected fit as \(X^2-S'X+R'=(X-t)(X-u)\), with both roots nonzero. Equation (4) gives \(3p^2-4pS'+6R'=0\). The coefficient of \(X\) in the numerator of \(4t(p-2u)Q(X)\) is
\[
          (t-p)(p-2u)-pu=pS'-p^2-2R'=-(p^2+2R')/4 .
\]
Since \(Q(a)=0,\ tpu=pR'\ne0\), this coefficient is nonzero. Then \(a=4pR'/(p^2+2R')=3R'/S'\), with \(S'\ne0\) by the primitive relation. These are exactly the two reflected scalar equations required by the previously completed quadratic field proof.

## 7. The forward paid comparison also transfers, despite raw output weights

For the forward scan do **not** use \(B^{-1}\) (it does not exist). Instead consider the original columns \(c\) and \(2d\) as row vectors on the transpose of the strict matrix \(A\), with clock \(C\) and with the original ordinary row \(b\) as the scalar moment vector (equivalently transpose the entire paid row argument). Reverse the physical indices of this comparison if expressing its row operator as strict lower. Thus its reverse physical scan is the original forward chronology. The first weighted row is the transpose of \(c\), its scalar density is \(X\,dX\), and its second row is \(2Ac-c^2=2d\), transposed. Every genuine lower word difference through costs one, two and three lands in \(F_2,F_3,F_4=dP_0,dP_1,dP_2\), respectively, and the true final cost-four defect is in \(F_5=dP_3+\mathbb Rm\).

This is the same paid matched-inlet argument with a possibly signed or zero scalar moment amplitude at a physical coordinate. For precision, the [weighted three-cost terminal obstruction](../erk12-nineteen-five-pure-distinct-active-exit/README.md#1-the-weighted-three-cost-obstruction) uses its moment column only to form the sums \(\beta X\omega,\beta X^2\omega\ne0, hX\omega=0\), and all its other steps are strictly causal operator and coefficient identities. Here those true sums are \(bc^2=1/3,\ bc^3=1/4,\ 2b(Cd)=0\), where \(\omega=b^\top\). Its three-site matched inlet and final cost-four obstruction do not use any nonzero moment amplitude at a particular coordinate. This also agrees with the [actual comparison's moment/normalization proof](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#1-exact-lower-states-and-just-the-final-fourth-read), which explicitly allows zero moment amplitudes of retained active sites. In our forward scan the nine active \(d\)-sites have zero ordinary weights, but nonzero actual \(d\)-state, so they are retained; no inversion of an ordinary zero weight is used.

The nine active clocks are singleton, with nonzero fit \(d=P(c)\). The deterministic first-density ratio at each active is \(c/(2P(c))\). The matched inlet and next-pair argument of the earlier rank-four proof therefore applies; its proof through first pair uses only the paid primitive states, and its nonzero cubic for the next pair holds since \(P(0)\ne0\) and the matched dirty \(P(p)\ne0\). The literal first quiet score has exactly three active predecessors and a matched active clock; it cannot be one of the two living roots of \(P\) (these are scored clean in the forward scan, but cannot have a same-clock dirty peer with \(P\ne0\)). The same is true of the forced second quiet score. Both selected quiet rows are nonendpoint S-sites. Any additional numerical copy of the clock of the final literal terminal remains much later and cannot be an early repeated quiet score at the matched pole; the six nonendpoint quiet clocks are distinct. Thus the first six retained forward rows are two pairs \(t,u,p,\mathrm{quiet}\ p,a,\mathrm{quiet}\ a\) as before, now in forward clock units.

The first genuine clean primitive \(J[XP](p)=0\) holds by strictness of the input \(C(P(c)-d)\) and \(F_4=dP_2\); the living roots of \(P\) are zero on that input, and at the matched first quiet clock its fit is nonzero. The paired ratio formulas therefore give \(3p^2-4Sp+6R=0,\ a=3R/S\) for the monic forward fit \(X^2-SX+R\), by the exact quadratic section of the [linear-fit exclusion](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-linear-fit-exclusion/README.md). The same genuine \(V,T\) identity gives \(p^5D_5(a)=a^3(6a^2-15pa+10p^2)D_5(p)\): on the quiet forward scores the accessory is now \(m_i=D_5(c_i)\) rather than \(b_iD_5(c_i)\), and the first-density row is \(c_i\) rather than \(b_ic_i\), so the scalar cancellation is identical. No backward full-order claim is used.

The selected two forward and two reverse quiet rows are four distinct original nonendpoint S-sites. Among the six such sites, at most one can have zero viewed clock in each scan, and the two living P-root sites cannot be an early forward matched score as just proved. Hence the first two forward scores occupy two among the first three S-sites, and the reverse two among the last three. Their distinctness and all the same-clock matches are physical statements rather than guessed orderings of numerical values.

We have thus earned the exact same scalar data (2),(3) and four distinct physical nonendpoint quiet clocks (1) of the [completed quadratic coefficient-field and moment proof](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-complete/README.md), together with its identical quiet signed quadrature (6). The remaining algebra in its §§2–5 uses **only** those scalar equations and quiet hull moments: the guarded degree-nine and degree-88 coefficient fields with their exact integral places make the first three columns of the quiet moment matrix have nonzero determinant, \(12\bmod19\) or \(26\bmod41\). Thus the same characteristic-zero exclusion applies without modifying or reproducing its arithmetic. All guarded factors \(R,R',S,S',p,q,9R-2S^2,9R'-2(S')^2\) in that proof are actual here: the endpoint roots are excluded by §1 and §2, the coefficient sums and distinctness by the two paired-clock formulas, and the doubled discriminants by actual first/second quiet distinctness.

This contradiction eliminates \(Bw\ne0\) as well as \(Bw=0\) under the supposed \(h\odot d\ne0\). It proves the stated two quadratic product equalities for the entire multiclock aligned two-escape chart.

The small attached replay checks the additional zero-middle-ratio and reflected two-root identities in §§2,6, plus the raw and quiet count/grade budgets. The complete prior arithmetic is reused by exact source pin, not reimplemented or sampled in this packet.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
