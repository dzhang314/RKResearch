# Terminal overlap is impossible; the remaining nine-label grids have no Lobatto interior clock

Consider a real strictly explicit 26-stage tableau of ordinary rooted order sixteen in the maximal-midpoint \(f_8=11\) chart with nine numerical quadratic seed labels on eighteen physical sites. Use the [high pooled-rank disposition](../erk16-width26-maximal-m19-excluded-m18-pruned/README.md): in this chart \(r=8\) or \(9\), the ranks are \((f_5,f_6,f_7)=(5,7,9)\), and the seven nonorigin silent offseed axes span \(G\subseteq F_7\). Its actual grade-six additional direction \(\mathbf w\) has nonzero signed pool on every seed label. The only live offseed stage is the literal terminal at clock \(1\). Here \(r\) counts seed fibres with nonzero pooled ordinary output weight, and the literal origin is seed-supported.

Then at \(r=9\) none of the nine original seed labels can equal the terminal clock. The remaining \(r=9\) grid has no interior Lobatto-9 node. The \(r=8\) case whose sole pooled-dead pair contains the literal origin also has no interior Lobatto-9 node. These exclusions do not rule out either of those remaining families.

## 1. A living seed label at the terminal is impossible

Suppose first \(r=9\), and a living seed label equals \(1\). The combined numeric ordinary output mass at \(1\) cannot cancel: otherwise there would be only eight nonzero numeric pools, including the origin at \(0\), and \(X\) times the square of the hull of the other seven labels would have zero quadrature but strictly positive integral. Thus there are exactly nine distinct ordinary quadrature nodes, including \(0\) and \(1\). Exactness through degree fifteen gives the fixed Lobatto-9 grid. In fact the hull of the seven remaining nodes is orthogonal for weight \(X(1-X)\) on \([0,1]\) through degree six, by multiplying the full hull by test polynomials through degree six.

At the literal terminal use the true grade-eight scalar model as in the [cardinal argument](../erk16-three-label-exact-lobatto-residual/README.md#3-a-terminal-cardinal-polynomial-fixes-every-live-outside-clock):
\[
            \mathbf u=\mathbf e_t-b_t\,\mathbf c\odot L_8'(\mathbf c)
                                   \in F_8 .
\]
Here \(L_8\) is the shifted Legendre polynomial normalized at one, and \(L_8'(1)=72\). The combined mass at \(1\) is \(1/72\), whereas the separate ordinary mass \(B_{\mathrm{seed}}(1)\) on the seed pair there is nonzero. It follows that \(u_t=1-72b_t=72B_{\mathrm{seed}}(1)\ne0\). The true columns \(G,\mathbf w,C\mathbf w,C^2\mathbf w\) vanish at \(t\), and they span ten dimensions by the nonzero signed seed pools of \(\mathbf w\) and their first two clock marks. Thus the full grade-eight space is
\[
                        F_8=G+\mathbb R\mathbf u+
                                 \mathbf w\mathbb R[X]_{\le2}(\mathbf c).
\]
At each of the seven nonzero proper Lobatto labels, \(\mathbf u\) vanishes on every physical seed row, by \(L_8'=0\) there. Consequently the actual pure correction at those rows depends only on the grade-six \(\mathbf w\)-value times a common quadratic.

Take the first five distinct proper positive seed labels in physical order, and repeat the [first-five determinant argument](../erk16-width26-fixed-lobatto-closed/README.md#1-the-first-five-positive-living-openings-force-one-quintic-equation) with \(\chi=1\). The earlier seed inputs are killed by the same hulls using \(X\), \(X-1\), and the already opened proper labels. The factor \(X-1\) makes the argument valid whether either same-clock seed site at \(1\) has appeared. The literal terminal itself is after all five openings. All offseed inputs that might contribute are from \(G\), and \(A G\subseteq F_8\); no aggregate row formula or earlier-closure premise is used here. The exact head guards apply and the same determinant must satisfy \(D(1)=0\). But the replay certifies \(D(1)\ne0\) in all 420 possible first-five patterns. Thus a living seed label at \(1\) is impossible.

The standalone replay.py uses the same rational root enclosures of \(715u^6-1001u^4+385u^2-35\) and outward dyadic integer arithmetic as the fixed-grid proof. Its needed tests are the 2,100 nonzero head guards and the 420 evaluations at \(1\). It also independently verifies the finite six-open guard used in the sibling fixed-grid analysis.

## 2. The remaining scalar grids and their disjointness from Lobatto

Write \(J_j\) for the monic degree-\(j\) orthogonal polynomial for weight \(X(1-X)\) on \([0,1]\), and \(K_j\) for that for weight \(1-X\). The interior order-nine Lobatto polynomial \(J_7\) is a nonzero scalar multiple of \(L_8'\). For example its claimed orthogonality follows directly from integration by parts with the shifted Legendre \(L_8\). Consecutive orthogonal polynomials for either positive weight share no root: the monic three-term recurrence has a nonzero coefficient on the preceding polynomial (the ratio of the two consecutive squared norms), so a common root would propagate down to the constant polynomial.

If \(r=9\) and there is no terminal overlap, all ten ordinary living labels are distinct, including \(0\) and \(1\). Let \(H_8\) be the monic hull of the eight other labels. Exactness through degree fifteen makes \(H_8\) orthogonal for \(X(1-X)\) through degree five. Since \(XJ_7\) already has the same monic leading term and orthogonality, the difference lies in the span of \(J_7,J_6\). Thus
\[
                        H_8=(X-\xi)J_7+\eta J_6 .
\]
If \(\eta=0\), all nine Lobatto nodes together with an extra distinct node would be living. But interpolating the ordinary weights by scalar polynomials through degree nine gives the unique rule on those ten nodes, namely the original nine-node Lobatto quadrature plus weight zero at the extra node. This contradicts its living pool. So \(\eta\ne0\), and consecutive coprimality shows \(H_8\) has no root of \(J_7\).

If \(r=8\) and the dead pair contains the literal origin, its dead clock is \(0\). The eight living seed clocks and terminal are distinct: there are nine living sources, and a collision would either leave at most eight nonzero pools including the live terminal at \(1\), or cancel that terminal pool and leave at most seven. Both options contradict scalar order sixteen. Let \(H_8\) be their seed hull. It is orthogonal for \(1-X\) through degree six by the same paid scalar moment argument. As \(XJ_7\) has this orthogonality and the same leading term,
\[
                            H_8=XJ_7+\eta K_7
\]
with \(\eta\ne0\), since \(H_8(0)\ne0\). The same comparison gives \(XJ_7=K_8+\gamma K_7\) for some real \(\gamma\). Thus \(J_7\) and \(K_7\) have no common root, by the consecutive coprimality of \(K_8,K_7\); consequently \(H_8\) and \(J_7\) share no root.

These are scoped exclusions for the high pooled-rank nine-label chart. The proof does not decide the no-overlap rank-nine family or the dead-at-origin rank-eight family over the reals.
