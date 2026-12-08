# M6-double invariant fourth at rank two: two physical mask clocks and sharp terminal residue

**Theorem.** Consider a real ordinary lower triangular width-twenty order-fourteen tableau with original rank tuple
\[
                (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),
\]
zero reverse invariant core, live numerical \(q\)-pools, \(C(2)\), forward invariant rank two and invisible fourth \(F_4\subset U\) (thus \(F_4=U\)). Then:
1. The true \(U\) has two distinct nonzero clock-support labels, exactly the first two distinct nonzero **physical** clock labels. Its literal axis count is one or two. In the nonliteral case it consists of one literal axis and a complete local \(q\)-kernel on two ordinary-zero dirty rows at the genuine affine root of \(L\) in \(d=qL(C)\); their clock is different from the literal axis and nonzero. In particular there is at most one head-only retained residual, with nonzero clock.
2. Write \(G=xD,\ D=L_7'/56\), for the actual anchored terminal scalar card, and \(\beta G=gR_4\), \(\deg R_4\le4\), on retained nonterminal dirties. Every actual nonterminal weighted clean's clock is a common root of \(G,R_4\). There is a sharp pooled signed measure on exactly \(17-k\) numerical labels, where \(k=\deg\gcd(G,R_4)\), annihilating degree at most \(15-k\), described below. It gives an exact ordinary deviation from the fixed Lobatto quadrature, including all actual active-pair and extra-head-only geometries.

The result is a structural restriction on the remaining invisible rank-two cell, not its exclusion. All visible rank-two cases were separately excluded. No unrestricted real stage bound is increased.

## 1. Actual low support and the first two nonzero clock labels

Use the [common live rank dispatch](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-live-rank-dispatch/README.md). The actual high anchored flag is
\[
 F_6=U+h\mathcal P_3,\quad F_7=U+h\mathcal P_4,\quad
 E_7=\mathcal P_7(\mathbf c)+F_7,\quad
 M_3=\mathbb Rd,\quad d=qL(C),\quad M_6=q\mathcal P_4,\quad M_7^0=q\mathcal P_5 .
\]
Actual origin row is zero by \(C(2)\), and terminal has \(c_s=1,b_s\ne0,Ae_s=0\). There are at least thirteen distinct signed-live \(q\)-pools, and the local \(E_7\) trace is full. The actual local invariant characterization is \(U=\ker_{\rm local}(b\odot-,q^{\mathsf T}-)\): its literal part \(K\) consists of joint-zero axes, and each ordinary-zero dirty block of \(n\) rows contributes its complete signed kernel of rank \(n-1\).

Since \(F_4\subset U\) and its rank is at least two, \(F_4=U\). Every localized nonliteral \(u\in U\) is a genuine grade-four pure vector, so \(du=qP_5(C)\) for a polynomial of degree at most five. Its localization forces that polynomial zero by the at least twelve other live dirty labels. Thus all nonliteral support of \(U\) is at the genuine affine root of \(L\) (if any). This includes any extra ordinary-zero coordinate at that clock; do not assume it literal.

With \(C(2)\), \(F_3\) is the line of the genuine cubic discrepancy
\[
                            w=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3 .
\]
Indeed the previous pure quadratic defect vanishes, and the actual rooted generation in grade three leaves just this scalar primitive. It is nonzero: at a first physical nonzero clock, the moment \(A\mathbf c=\mathbf c^{\odot2}/2\) forces its own diagonal to be half that clock, making its cubic discrepancy nonzero.

Let \(a\ne0\) be the first physical nonzero clock, and \(b\ne0,a\) the next **distinct** physical nonzero clock, which exists by true positive scalar quadrature (otherwise use the square of \(x(x-a)\) of degree four). Every physical row at \(a\) before this second distinct debut has accessible nonzero labels only \(a\); by \(C(2)\),
\[
                 (A\mathbf c^{\odot2})_i=a(A\mathbf c)_i=a^3/2,
                                   \qquad w_i=a^3/6\ne0 .
\]
On every preceding zero-clock row (even after a row at \(a\)), the same identity gives \((A\mathbf c^{\odot2})_i=a(A\mathbf c)_i=0,\ w_i=0\). Thus \(a\) is an actual support label of \(U\). If the first physical row at \(b\) were outside that support, both \(w_i=0\) and \((Aw)_i=0\) there, since \(A F_3\subset F_4=U\). The latter identity forces the sum of its actual taps into earlier \(a\)-rows zero because all those \(w\)-values equal the same nonzero \(a^3/6\), and all earlier zero-clock values and its own \(w_i\) vanish. The two genuine scalar moments \(A\mathbf c=b^2/2,\ A\mathbf c^{\odot2}=b^3/3\) at this row would then give its identical diagonal equal to both \(b/2\) and \(b/3\). This is impossible. Hence \(b\) too is a support label of \(U\), with actual support at that first physical debut.

The maximal invariant \(U\) has rank two and splits over clocks. Thus there are exactly two supported clock labels, both nonzero; each contributes rank one. Since every nonliteral component is at the single root of \(L\), \(K\ne0\). If \(\dim K=2\) the two literal physical axes have the distinct clocks \(a,b\). Otherwise \(\dim K=1\) and the one complete nonliteral local signed kernel is on exactly two ordinary-zero dirty rows at the affine root of \(L\), with clock different from that literal axis. A zero-base residual in its chronological quotient requires the raw signed sum on the pair zero, so the pair is an opposite-weight common indicator. This is the sole possible zero-base, at a nonzero clock. We do not assume that every nonliteral kernel is an indicator when its raw signed sum is nonzero.

For reference the actual rank-five pure space satisfies \(f_5=4\). The invariant-fourth two-detector gives \(f_5\ge f_4+2=4\); if \(f_5=5\), equality in the backward cap \(F_5\subset U+h\mathcal P_2\) makes \(h,Ch,C^2h\) genuine grade-five marks. Then \(E_6=E_5+CE_5\). Since \(d\) annihilates \(E_{10}\), its products with \(h,Ch,C^2h\) annihilate \(E_5\). By the two successive shifts this gives \(dh,d(Ch)\in M_7^0=q\mathcal P_5\). The ordinary products \(bh,bCh,bC^2h\) all belong to \(M_5\subset q\mathcal P_3\); comparing the clock shifts on at least thirteen numerical live labels gives \(bh,bCh\in q\mathcal P_2\). Both profiles are therefore admissible in §3 of the common live dispatch. The profile of \(h\) is nonzero by its zero-kernel result, and the profile of \(Ch\) is its clock multiple by the true pointwise product. They are independent, contradicting the profile rank-one bound. Thus \(F_5=U+h\mathcal W(C)\), \(\mathcal W\) a genuine two-dimensional polynomial plane in \(\mathcal P_2\). No common-root assertion about \(\mathcal W\) is inferred below from an unearned grade-nine \(q\)-annihilation.

## 2. Actual terminal denominator and the sharp signed measure

Project causally along \(U\), eliminating the earliest actual independent local coordinates, with \(\pi,E,\beta=\pi\mathbf1,g=\pi h\) and nonzero bases normalized one. The physical origin is retained and has head zero; terminal is retained last with base one, head zero. The actual local trace of the numerical quotient spans \(\beta,g\). All retained dirty coefficients of \(\bar q=q^{\mathsf T}E\) are nonzero: a base-one compressed ordinary-zero pair has its nonzero pooled weight; a head-only residual (if any) retains the nonzero signed coordinate while its scalar base is zero. The ordinary row \(\bar b=b^{\mathsf T}E\) kills omitted \(U\) locally. In particular all scalar \(b\)-moments through thirteen and the signed moments \(q\mathcal P_{11}\), headed \(qh\mathcal P_8\), transfer as numerical sums with \(\bar b\beta,\bar q\beta,\bar q g\), respectively.

The actual terminal scalar model is \(G=xD\), using the literal zero origin and positive \(x(1-x)\)-Gram; its actual \(e_s\in E_7\) representation gives
\[
                             gR_4=\beta G
\tag{1}
\]
on all retained nonterminal rows, after sign normalization of the head polynomial \(R_4\in\mathcal P_4\). It is nonzero, as there are at least thirteen live signed labels and \(G\) has just seven roots. Here \(D\) has six distinct proper roots, \(D(0)=D(1)=1\). Weighted nonterminal cleans are distinct fixed roots of \(G\), and have fixed ordinary Lobatto weights; there are at most two by the true ordered proper-column guard in the common dispatch. Let \(m\) count these cleans (not terminal). All are untouched physical axes with \(g=0,\beta=1,q=0\). The retained dirty count is \(17-m\).

Put
\[
       T=\gcd(G,R_4)\text{ monic},\quad k=\deg T\le4,\quad
                              Q=G/T,\quad M=R_4/T .
\]
Then \(\deg Q=7-k,\deg M\le4-k,\gcd(Q,M)=1\). On all ordinary numerical dirty labels away from roots of \(T\) (except a possible head-only residual at a nonfixed root of \(M\)), the scalar base is one, \(M\ne0\), and \(g=Q/M\); normal dirty labels are distinct by full local trace. A head-only residual (\(\beta=0,g\ne0\)) has \(R_4=0\) by (1). At every root \(\tau\) of \(T\) we have the exact local signed moment
\[
                          \sum_{c_i=\tau}\bar q_i
                                 [M(\tau)g_i-\beta_i Q(\tau)]=0.
\tag{2}
\]
This follows by comparing the actual difference \(M g-\beta Q\), supported in signed weight only on those roots (also zero on any nonfixed head-only residual because \(M=0,\beta=0\)); its scalar multiplications of degree \(0,\ldots,k-1\) have signed sum zero by the paid ordinary scalar signed and headed moments. The respective polynomial degrees are at most six and three, so Vandermonde isolates the fixed roots. No true \(q h^2\) read is used.

At a root \(\tau\) of \(T\) which is **not an actual weighted clean**, if \(M(\tau)\ne0\) there must be a genuine mismatch \(M g\ne\beta Q\) on a dirty there (absence is included in the no-mismatch hypothesis). Otherwise the actual contrast \(Q(\mathbf c)-M(C)h\), projected as \(\beta Q-gM\), paired ordinarily with the fixed degree-seven Lobatto cardinal at \(\tau\), would have value zero: other possible support is at other fixed roots of \(T\) or the actual weighted cleans, killed by that cardinal. Omitted \(U\) has ordinary zero. The nonfixed head-only residual contributes zero. Yet its scalar-model integral equals \(\beta_\tau^0 Q(\tau)\ne0\), using true quadrature through thirteen and the fact \(k\ge1\): scalar degree \(7-k\le6\), marked degree at most \(4-k\le3\) in the genuine \(h\mathcal P_3\subset F_6\), allowing the additional cardinal degree seven. This is a contradiction. Hence (2) and full local trace force exactly two retained dirty peers at this root, with distinct independent \((\beta,g)\) values. Their pooled signed weight \(Q_\tau=(q)_\tau=\sum\bar q_i\beta_i\ne0\) (if two base-one peers, the contrary would force equal heads; if one head-only, the other's nonzero base-one coefficient gives it). Their genuine centroid is \((qh)_\tau=(Q/M)(\tau)Q_\tau\).

If \(M(\tau)=0\) at such a nonclean fixed root, the same cardinal forces an actual base-live dirty there (otherwise the whole contrast has zero ordinary product). Equation (2) gives \(Q_\tau=0\). Hence two dirty peers both base one, opposite signed weights, distinct heads; their pooled headed weight \((qh)_\tau\ne0\). No extra head-only row can coexist there.

At a root \(\tau\) of \(T\) which **is** a weighted clean, the local trace already includes its \((1,0)\) physical row. There can be at most one retained dirty at this same label. If \(M(\tau)\ne0\), (2) forces a present dirty to be base one with the normal nonzero head \(g=Q(\tau)/M(\tau)\); it cannot be head-only. If \(M(\tau)=0\), (2) forces any dirty at that label to have zero base and nonzero head. Both allow an absent dirty label there. A weighted clean's signed coefficient is zero, kept separate from any same-label dirty's coefficient.

Let \(k_c\) count the roots of \(T\) which are weighted nonterminal clean clocks. There are exactly \(k-k_c\) dirty-pair collisions from the nonclean roots of \(T\), by the preceding paragraphs; all other dirty labels occur only once in the quotient. Define pooled numerical \(\lambda\) at each actual dirty label where \(M\ne0\) by \(q_{\rm pool}/M\). At each actual label where \(M=0\) use \((qh)_{\rm pool}/Q\), nonzero: for a repeated active dirty pair by distinct heads and opposite weights, for a lone head-only at a clean or nonfixed clock by its nonzero actual raw signed coefficient and head. All such \(Q\) are nonzero. Equations (1),(2) imply the exact numerical relations
\[
                              q_{\rm pool}=M\lambda,\qquad
                             (qh)_{\rm pool}=Q\lambda .
\tag{3}
\]
Every actual dirty label contributes a nonzero \(\lambda\)-weight and no hypothetical absent label is assigned weight.

Now \(\lambda\) annihilates \(M\mathcal P_{11}+Q\mathcal P_8=\mathcal P_{15-k}\). Indeed these spaces of dimensions twelve and nine intersect in \(M Q\mathcal P_{4+k}\), dimension \(5+k\), by coprimality and the respective degree bounds. Their dimension \(16-k\) equals that of the indicated polynomial space, and their degrees do not exceed \(15-k\). A nonzero measure with these moments must have at least \(17-k\) actual supported labels by scalar Lagrange interpolation. But the actual distinct-label count is precisely
\[
                              17-m-(k-k_c).
\]
Since \(0\le k_c\le m\), the inequality forces \(k_c=m\), and the actual support has exactly \(17-k\) labels. Thus **every** weighted nonterminal clean clock is a common root of \(G\) and \(R_4\). Moreover on the actual monic support hull \(V\) the sharp law is \(\lambda=\eta/V'\), \(\eta\ne0\). This is a pooled numerical statement including the synthetic but measured residues above, not a claim about raw individual signs.

## 3. Exact ordinary deviation from fixed Lobatto

Let \(C_0\) be the monic hull of all \(m\) actual nonterminal weighted clean clocks; \(C_0\mid T\) has just been proved. Set \(A_c=T/C_0\), its roots exactly the \(k-m\) fixed nonclean active pairs. Let \(Q_T\) be the hull of present normal head-zero dirty labels (roots of \(Q\)), of degree \(t\), including any actual ordinary-zero ones. Denote by \(K_0\) the hull of all ordinary normal head-live dirty labels, including a possible dirty base-one head at a weighted clean's same numerical clock. Finally let \(E_{\rm ex}\) be the hull of the head-only dirty label, if present and not already included among the nonclean active pairs; otherwise take \(E_{\rm ex}=1\). Its degree is zero or one. It is nonempty only at an actual root of \(M\): either at a repeated common root with a weighted clean, or at a nonfixed root of \(R_4\). These label sets are disjoint. The actual sharp law from §2 is
\[
                        \lambda=\eta/(A_c Q_T E_{\rm ex} K_0)' .
\tag{4}
\]
In particular \(\deg K_0=17-2k+m-t-\deg E_{\rm ex}\).

The true ordinary head product is \(bh=qB(C)\), \(\deg B\le1\), by comparing \(bh,bC^3h\in M_6=q\mathcal P_4\) on the many actual live labels. On compressed ordinary-zero blocks this identity transfers as \(\bar b g=\bar q B\) since all raw \(b=0\) there and raw \(q\ne0\) force \(B=0\) at their clock. At each present normal head-zero root the actual \(\bar q\ne0\) forces \(B=0\), so \(B=Q_T B_1\) with \(\deg B_1\le1-t\), zero allowed.

For each normal base-one head at a root of \(K_0\), its ordinary ratio is \(\bar b/\bar q=B M/Q\). By (3),(4) this gives its actual ordinary weight from the residue of the rational function
\[
                       \frac{\eta B_1 M^2}{A_c Q E_{\rm ex} K_0}
                         =\frac{\eta B_1 M^2}
                                    {(G/C_0) E_{\rm ex} K_0}.
\tag{5}
\]
At an actual same-clock weighted clean, that clean's physical fixed mass \(\beta^0\) already cancels in the deviation, so the rational residue on \(K_0\) is the additional dirty weight, as required. At an extra head-only label \(M=0\), its simple \(E_{\rm ex}\) factor is canceled by \(M^2\) and there is no rational residue, matching its zero ordinary weight. The numerator degree is at most \(9-2k-t\), and denominator degree \(24-2k-t\); these residues annihilate polynomial moments through thirteen, by the zero residue at infinity. The true ordinary deviation from Lobatto has those same moments by the original order conditions. After matching all normal head weights, their difference is supported only at the fixed roots of \(G/C_0\): the normal head-zero roots and actual nonclean active pairs. All weighted clean clocks' fixed masses separately cancel. Since this is a set of at most seven distinct roots, scalar interpolation shows the difference zero.

Thus (5) gives the exact ordinary deviation, at normal and active fixed roots as well. For example at a nonclean simple active root \(\tau\), with \(G_\tau=Q(\tau)/M(\tau)\) and live \(Q_\tau=q_{\rm pool}\), its rational residue is \(B(\tau) Q_\tau/G_\tau\); the actual ordinary pool minus \(\beta_\tau^0\) equals precisely that value. At a repeated active root \(M(\tau)=0\) the ordinary pool equals its fixed \(\beta_\tau^0\). If \(B=0\), all ordinary weights are confined to the fixed Lobatto grid, with every fixed mass realized (this follows directly from (1) and the actual ordinary-zero products, or from (5)). No sign is assumed for raw \(b\)-weights in the general identity.

These sharp relations concern the genuine high terminal card and actual support, independently of the more delicate fifth-plane/early-head chronology and the extra \(E_8\) direction. They reduce that remaining invisible-fourth analysis without claiming its closure.

## Replay

The direct inputs are true anchored flags, fixed proper-cardinal arithmetic and the earlier exact projected local characterization. The new proof uses the low raw chronology and signed/ordinary numerical interpolation only; it adds no Lean-native theorem or unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
