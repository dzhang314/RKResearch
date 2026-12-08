# The rank-four ordinary image in the aligned two-escape chart is impossible when the quadratic is living

**Theorem.** No real strict nineteen-stage ordinary order-twelve tableau has the actual alignment \(bA=b(I-C)\), pure ranks \((f_5,f_6)=(5,7)\), full spread \(F_6=F_5+CF_5\), the two-escape flag \(\dim(W+WC)=7\) for \(W=L_5=\operatorname{Ann}E_6\), multiclock second adjoint \(h=2b(I-C)A-b(I-C)^2\), and
\[
          Bd\ne0,\qquad \dim BF_5=4,\qquad
          B=\operatorname{diag}(b),\quad d=Ac-c^{\odot2}/2.
\]
The entire stated rank-four case is excluded, including ties of an active clock with a quiet living clock, arbitrary signed individual weights, and all original placements of its three raw positions. The proof does not require the fifth accessory row to be localized. The unrestricted real ERK12 interval remains **19–20**; in particular the rank-five ordinary image is not excluded here.

Use true grade equal to rooted size minus one, \(Y=I-C,\ \beta=bY=bA\). All chronological order in the next proof is **reverse physical order**, not the ordering of numerical clocks.

## 1. The fixed living quiet labels and a genuine matched reverse inlet

The [actual two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#6-multiclock-nonzero-bd-the-four-dimensional-ordinary-image) supplies the exact original-coordinate flags
\[
 \begin{gathered}
 L_2=\mathbb Rh,\quad L_3=hP_1(Y),\quad L_4=hP_2(Y),
 \quad W=hP_3(Y)\oplus\mathbb R\sigma,\quad K=0,\\
 Bd=\lambda h,\quad \lambda\ne0,\quad
 F_6=dP_4(C)+wP_1(C),\quad Bw=0.
 \end{gathered}
\]
Here \(K\) is the maximal invariant part of \(W\). There are exactly eleven \(h\)-active physical sites, all living, all dirty, with pairwise distinct numerical clocks. The other eight sites consist of five quiet living and three raw quiet. The nonzero dirty fit is a scalar multiple of a quadratic factor of the fixed polynomial
\[
 D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
The quiet living sites have exactly one physical row at each of the two endpoints and the three other interior roots of \(D_5\), all with positive fixed weights. The endpoint rows are literal origin and terminal. Since \(D_5(1-X)=-D_5(X)\), we can express the fit in reflected units by
\[
       d_i=kP(Y_i)\quad(h_i\ne0),\qquad
       P(X)=(X-\alpha)(X-\gamma),\quad k\ne0,
       \quad \alpha,\gamma\in Z(D_5),\quad\alpha\ne\gamma.
\]
Thus at every \(h\)-active original site \(P(Y_i)\ne0\) and
\[
                    \frac{\beta_i}{h_i}=\frac{L Y_i}{P(Y_i)},
                    \qquad L=\lambda/k\ne0.                  \tag{1}
\]
No such ratio is asserted on the quiet sites.

Retain only the original positions at which at least one of \(\beta,h\) is nonzero. The [paid state comparison](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#1-exact-lower-states-and-just-the-final-fourth-read) shows that every lower state through weighted cost three is supported on these positions, because it is a polynomial mark of \(\beta,h\). Restriction of a true final weighted cost-four word is therefore exact, including all such defect rows in \(W|_{\rm retained}\). The retained principal restriction of \(A\) remains strict, the moment column is just the restricted constant, and any normalization by nonzero coordinate amplitudes can equivalently be undone by diagonal conjugation. Unlike the general comparison there are no \(h\)-active repeats to fold, since the eleven active clocks are distinct. This comparison is only for the stated paid words, not an assertion of ordinary order for the shorter tableau.

The necessity part of the [same paid comparison](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#2-a-forced-matched-inlet-then-the-spectral-veto) gives its matched nonunit inlet. In the present distinct-active case it must be the first quiet scored coordinate in reverse order. It has exactly three subsequent physical \(h\)-active positions in the comparison, their clocks pairwise distinct, and its first strict primal successor has its own nonzero reflected clock \(p\). Consequently the first four retained positions in reverse order are
\[
                          t,\ u,\ p,\ \text{quiet }p ,
\]
where \(t,u,p\) are distinct, \(p\ne0,\ t\ne0\). Let \(j\) be that literal quiet coordinate. The true comparison commutator
\[
                       \mathcal D=AY-YA-A^2
\]
satisfies \(\mathcal D e_j=0\) by the matched inlet theorem. The fourth primitive defect \(\beta A^4-\beta Y^4/(2\cdot3\cdot4\cdot5)\) has a nonzero read there: the first term is zero by strictness with three successors, whereas \(\beta_j\ne0,\ p\ne0\). It is the exact restriction of a genuine original grade-five row. As \(h_j=0\), it proves \(\sigma_j\ne0\).

For use below the first three \(h\)-active ratios can all be read exactly. The terminal active row has \(\beta_t/h_t=-1/t\). For the nonzero barycentric comparison column \(z=Ae_j\), the matched inlet calculation gives
\[
 h_i z_i=\frac{\kappa}{[(X-p)(X-u)(X-t)]'(Y_i)},\qquad
 \beta Y^k z=\frac{\beta_j p^{k+1}}{2+k}\quad(k=0,1,2).
\]
The nonzero constant \(\kappa\) and the three ratios follow using the two-other-node cardinal polynomials in these three moments. Explicitly,
\[
 \kappa=\frac{t\beta_j p^2(p-2u)}{12}\ne0,\quad
 \frac{\beta_u}{h_u}=\frac{2t-p}{t(p-2u)},\quad
 \frac{\beta_p}{h_p}
       =\frac{3p^2-4p(u+t)+6ut}{t p(p-2u)}.                   \tag{2}
\]
These are the barycentric identities of the [localized comparison's initial section](../erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic); the displayed \(p\)-ratio follows by multiplying the \(k=0,1,2\) moments by coefficients of \((X-u)(X-t)\). In particular the calculation has not divided by \(u\) or assumed a nonzero reflected clock at that middle active row. The guards \(t,p,p-2u\ne0\) and the distinctness are actual.

## 2. A second matched quiet score is forced before any further active clock

Define the true weighted row (of absolute grade at most three)
\[
 V=(Y-p)\bigl[\beta(Y-p/2)+h(1-p/(2t))\bigr].
\]
It vanishes at all four inlet rows by (2) and the terminal ratio. The genuine weighted primitive of its \(\beta\)-part is \(\beta Y(Y-p)^2/4\); its cost-three difference belongs to \(L_4=hP_2\). At the active \(p\)-row strictness gives \((VA)_p=0\), so the pure quadratic multiplier has a root at \(p\). Hence for a genuine affine polynomial \(Q\),
\[
 VA=(Y-p)\bigl[\beta Y(Y-p)/4+hQ(Y)\bigr],\qquad
 4 t(p-2u)Q(X)
     =tpu+\bigl[(t-p)(p-2u)-pu\bigr]X.                         \tag{3}
\]
The interpolation formula follows from the two zero reads at \(t,u\):
\(Q(t)=(t-p)/4,\ Q(u)=-(\beta_u/h_u)u(u-p)/4\).
This is purely the lower-state calculation in the earlier comparison; no localization of \(\sigma\) is needed for (3).

There is another retained position because eleven active sites exist. At the next retained position after the inlet, \(VA=0\) by strictness. If it were quiet scored at an off-\(p\) clock, formula (3) would be nonzero: its \(h\)-read is zero, its \(\beta\)-read is nonzero, and its reflected clock is neither 0 nor \(p\) (the quiet living labels are distinct). Thus this is the first new active label \(a\notin\{t,u,p\}\), with \(VA=0\). It cannot be zero: then \(Q(0)=0\), which by (3) forces \(u=0\), a forbidden repeat. Its true \(V\)-read is nonzero, as the ratio supplied by \((VA)_a=0\) and (3) gives the exact identity
\[
          V_a/h_a=\frac{p^2(a-t)(a-u)}{2a t(p-2u)}\ne0 .        \tag{4}
\]

The row \(V\mathcal D\) has zero model and absolute grade at most five, hence belongs to the restriction of the actual \(W=hP_3+\mathbb R\sigma\). Its read at \(j\) is zero by \(\mathcal D e_j=0\). As \(h_j=0\) and \(\sigma_j\ne0\), its accessory coefficient vanishes. Moreover its reads at the four distinct active labels \(t,u,p,a\) are zero by strictness (all predecessors in reverse order have zero \(V\)). Thus the actual degree-at-most-three multiplier of \(h\) vanishes, and
\[
                              V\mathcal D=0                     \tag{5}
\]
on this entire comparison. This proves the identity without any assumption that the accessory is localized or that later peers obey the same ratio.

At any \(h\)-active clock \(X\not=p\), (1) and (3) say that \(VA=0\) if and only if
\[
                      R_3(X)=LX^2(X-p)+4P(X)Q(X)=0.             \tag{6}
\]
This polynomial of degree at most three is nonzero: otherwise \(P\) would divide \(LX^2(X-p)\), impossible since its distinct nonzero roots are the two omitted *interior* fixed labels, neither equal to the quiet living \(p\). It has the three distinct roots \(t,u,a\) by their true zero \(VA\)-reads. Thus there is no other root, including when \(u=0\).

Consider the next retained position after \(a\). Every earlier reverse \(VA\)-read is still zero and the only earlier nonzero \(V\)-read is at \(a\), by (4). Consequently (5) reads exactly
\[
                         (Y_i-a)(VA)_i=0
\]
there, since \(VY A\) on this coordinate is \(a (VA)_i\) and \(VA A\) is zero. It cannot be a new \(h\)-active label: that label would be distinct from all four preceding active labels, and its zero \(VA\)-read would give a fourth root of (6). So it is quiet scored. Its reflected clock is necessarily \(a\), because the first factor above would otherwise force zero \(VA\), yet (3) is nonzero on a new quiet score away from \(p,0\). We have proved the actual first six retained positions:
\[
                     t,\ u,\ p,\ \text{quiet }p,\ a,\
                                \text{quiet }a.                 \tag{7}
\]
The two quiet scored rows at \(p,a\) are distinct. Neither can be physical origin (that row is latest in reverse order, with several active sites still required after these six), nor physical terminal (where \(\beta=0\)). They are therefore two of the three remaining interior fixed labels. In reflected coordinates, the four numbers \(\alpha,\gamma,p,a\) are distinct roots of \(D_5\). This is the only fixed-clock conclusion used in the algebra that follows.

## 3. Three forced ratio equations have no solution

Write
\[
                  P(X)=X^2-SX+R,\qquad
                  S=\alpha+\gamma,\quad R=\alpha\gamma\ne0 .
\]
Equation (1) at \(t\) gives \(L=-P(t)/t^2\). Its readings at \(u,p\) are the two ratios (2), and its new reading at \(a\) obeys (6). Substitute \(L\) and multiply only by the actual nonzero denominators \(t,p,p-2u,P(t),P(u),P(p),P(a)\), where needed. In particular the following polynomial equations hold without any division by \(u\):
\[
 \begin{split}
 E_0&=-P(t)u(p-2u)-tP(u)(2t-p)=0,\\
 E_1&=-P(t)p^2(p-2u)
               -tP(p)[3p^2-4p(u+t)+6ut]=0,\\
 E_2&=-P(t)a^2(a-p)(p-2u)
               +tP(a)[tpu+((t-p)(p-2u)-pu)a]=0 .
 \end{split}                                                   \tag{8}
\]
Exact expansion factors these as \(E_0=(t-u)F_0,\ E_1=(p-t)F_1,\ E_2=(t-a)F_2\), where each \(F_i\) is bilinear (affine in each of \(t,u\)). The factors divided out are all nonzero by the actual distinct active labels. Explicitly,
\[
 \begin{split}
 F_0={}&pr-2rt+u(-pt-2r+2st),\\
 F_1={}&2u(2p^2t+pr-3pst+3rt)
                 -p(3p^2t+pr-4pst+4rt),\\
 F_2={}&u(-a^2pt-2a^2r+2a^2st+2apr-apst-2art+prt)\\
       &\hspace{7mm}-ap(-apt-ar+ast+pr-rt),
 \end{split}
\]
with lower-case \(s=S,\ r=R\) used solely in this short coefficient display. No tableau weight or stage count is denoted by these two lowercase letters here.

Eliminate \(u\) from the common-zero affine equations \(F_0=F_1=F_2=0\) by their \(2\times2\) determinants. Their exact factorizations (verified in the attached replay) give
\[
 \begin{split}
 0={}&t(3p^2-4pS+6R)[(p^2-2pS+2R)t+pR],\\
 0={}&t(ap^2-apS+2aR-pR)
                   [(-ap+2aS-2R)t+R(p-2a)].
 \end{split}                                                   \tag{9}
\]
This determinant necessity holds even if an individual affine coefficient is zero; no particular pivot of an actual row has been divided by. The fixed-root gates below show that both scalar factors outside the brackets are nonzero, and \(t\ne0\). Thus the two affine equations in \(t\) in brackets must both hold. Their exact coefficient determinant is
\[
                         R(p-a)(p^2-2pS+4R).                  \tag{10}
\]
The third fixed-root gate says it is nonzero. This contradicts (9) and completes the stated rank-four exclusion.

## 4. Complete fixed-root certificate

At split prime 113, the five roots of \(D_5\) are \(7,21,57,93,107\), all distinct and nonzero, with none equal to 1. The leading coefficient 132 is a unit. Choose any two distinct roots \(\{\alpha,\gamma\}\) for \(P\), and any ordered pair of distinct other roots \(p,a\). There are exactly \(10\cdot3\cdot2=60\) tuples. For the two fixed factors in (9) and the determinant (10), the products over all sixty tuples are respectively \(83,2,99\bmod113\). In particular each factor is nonzero for every real algebraic tuple: monic normalization makes the roots integral at a place of the splitting field above 113, and every characteristic-zero assignment reduces to one of the tested tuples. No possible pole or reduction of the unknown \(t,u\) is used in this argument, nor are they assumed algebraic before the contradiction.

The replay verifies (2)–(4)'s calibrated affine formulas, all three exact factorizations of (8), the two eliminants in (9), and (10), in the integer polynomial ring, followed by the complete fixed-root products. The original paid-rank and strict chronology proof is written, not a new native Lean certificate.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
