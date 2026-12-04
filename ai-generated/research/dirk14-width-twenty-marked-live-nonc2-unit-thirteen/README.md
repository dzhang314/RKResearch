# Marked non-C(2) unit-seventh DIRK14: thirteen dirty singletons and two clean rows

**Scope.** In the original real ordinary lower triangular width-20 order-14 chart \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19,\delta=0\), assume \(C(2)\) fails. Then there are exactly thirteen actual dirty labels, all singleton, exactly four literal joint ghost axes, and exactly two nonterminal weighted clean rows. The pure ranks are \(f_4=3,\ f_5=4\) with a visible fifth head. The latest actual clean clock has a short finite list of necessary algebraic values. This is a reduction, not an exclusion of that last chart.

Use the true terminal \(q\)-bands and \(\mathbf e_s\) mark from the [rank-six live support cap](../dirk14-width-twenty-marked-live-q-label-cap/README.md); the two leading adjoints can be zeroed without changing any low data through grade twelve, and \(A\mathbf e_s=0\). A dirty row has \(q_i\ne0\); a nonterminal clean row has \(b_i\ne0,\ q_i=0\). The genuine \(F_7=F_6+CF_6\) for \(\delta=0\) is terminal-zero and vanishes on every actual clean row. Bars denote linear restriction, not a separate tableau.

## 1. At most two actual nonterminal clean rows, even when q-pools are live

For clean \(j\), the actual \(\bar e_j\in\bar E_6\), so
\(\mathbf e_j=H_j(c)+f_j+\lambda_j\mathbf e_s\) with \(f_j\in F_6\). Its weighted scalar tests determine \(H_j(x)=b_j(1-c_j)K_6^{(1-x)}(c_j,x)\), with \(H_j(c_j)=1\), \(H_j(c_i)=0\) at every other clean row. In particular clean labels are distinct and different from one. Since \(A\mathbf e_s=0\) and the true \(F_7\) vanishes on clean coordinates,
\[
                         A_{ij}=(JH_j)(c_i)\qquad(i,j\text{ clean}).
\]

Pick one clean clock \(a\). The polynomial \((x-a)K_6^{(1-x)}(a,x)\) is nonzero and belongs to the degree-at-most-seven pencil orthogonal to \(\mathcal P_5\) under \((1-x)dx\): its weighted integral against each \(Q\in\mathcal P_5\) reproduces \(((x-a)Q)(a)=0\). Its roots include every clean clock. The pencil is spanned by \(K(x)=K_6^{(1)}(x,1)\) and \(L=L_7\), the ordinary endpoint kernel and shifted Legendre polynomial, by the same orthogonality checks. If the mesh polynomial is \(K\), its six roots are the ordinary degree-six Gaussian nodes for \((1-x)dx\); at its roots the weighted degree-six kernel reduces to its degree-five kernel (the highest orthogonal term vanishes). The clean \(H_j\)'s are thus their degree-five cardinals. All ordered distinct primitives are nonzero by the split-prime check at 40849 (30-factor product 6475). If the mesh polynomial is \(L\), the corresponding seven cardinals have the already [verified](../dirk14-width-twenty-tight-quadratic-five-ghost-reduction/README.md#1-two-clean-rows-would-require-a-nontriangular-gauss-pair) nonvanishing Gauss-pair primitives. Both cases allow at most one actual clean row.

Otherwise the common pencil member can be scaled to \(S=K+\kappa L\) with real finite \(\kappa\ne0\). It has seven simple real roots by the elementary interlacing of consecutive orthogonal polynomials for the positive weight \((1-x)dx\) (a nonzero monic degree-seven member of the pencil is the degree-seven orthogonal polynomial plus a constant times the degree-six one). The reference weighted quadrature there is exact through degree twelve by division by \(S\), with positive cardinal-square weights. This shows \(H_j\) is exactly the corresponding degree-six cardinal for every clean row, with no assumption that the other actual nodes are on this reference mesh.

If there were three clean rows, the latest clean clock \(u\) and two earlier clean rows would give \(JB_u=0\) at two other roots of its \(B_u=(K(x)L(u)-K(u)L(x))/(x-u)\). By the [moving norm](../dirk14-width-twenty-marked-zero-pool-four-clean-exclusion/README.md), this forces its exact degree-120 polynomial \(Q(u)=0\), regardless of the value of the terminal weight or presence of other dirty clocks. But \(B_u\) and \(JB_u\) have no common root at any such allowed \(u\) by the [unit-case primitive Bézout certificate](../dirk14-width-twenty-marked-nonc2-zero-pools-complete/README.md#2-zero-clean-masks-and-the-independent-earlier-row-test). The same guard transfer applies: \(K(u),L(u)\ne0,\ u\ne1\) for an allowed clean clock of this pencil, and the fixed rational \(Q\) is guard-coprime. Thus there are at most two nonterminal clean rows.

## 2. The two clean rows force the narrow physical census

The terminal contrast guard in the live-label cap with \(k=4\) applies because there are at most three clean clocks when including the terminal. Consequently \(F_4\) is jointly silent and \(f_4\ge3\) by non-\(C(2)\) growth. Its support is the literal joint-zero coordinate space \(U_0\). This space is genuinely in \(F_6\): a retained joint ghost axis lies in \(\bar E_6\), and its scalar component is zero by the actual weighted Gram. The terminal-zero property of \(F_6\) lifts that same literal axis. In particular \(U_0\) is clock-invariant, so \(\dim U_0\le4\) by the actual grade-six outgoing three-detector bound into the rank-seven \(F_7\).

If there are at most one nonterminal clean, the same terminal guard at \(k=5\) makes \(F_5\) jointly silent; \(f_5\ge4\) implies \(F_5=U_0\) dimension four and \(f_4=3\), impossible by the elementary two-debut coordinate-mask dimension test. Hence there are exactly two nonterminal clean rows. Let \(a,b\) be their reflected clocks, both distinct and nonzero. For \(f\in F_5\), the earlier contrast \(bR(1-c)-qT(1-c)\) has supporting reflected clock hull \(G=y(y-a)(y-b)\). Testing \(GR\) against \(\mathcal P_5\) makes
\[
                              (y-a)(y-b)R(y)
\]
orthogonal to \(\mathcal P_5\) under \(y\,dy\). This is the reflected version of the same degree-seven pencil, and its value zero at a clean clock restricts it to a one-dimensional line (the consecutive orthogonal polynomials cannot both vanish there). Thus the visible polynomial map \(F_5\to\mathcal P_5,\ f\mapsto R\) has rank at most one; its kernel is jointly silent. If \(U_0\) has dimension three then \(F_4=U_0\) is invariant, forcing \(f_5\ge5\) by the outgoing two-detector bound. The silent kernel would then have dimension at least four, impossible. Hence \(U_0\) has dimension four. Counting four ghosts and two weighted clean physical rows amongst the nineteen nonterminal slots leaves at most thirteen \(q\)-dirty slots. The proved \(n\ge13\) therefore gives exactly thirteen singleton dirty rows.

The maximal invariant \(U\subset F_6\) now equals \(U_0\) by the same rank-six outgoing bound. The actual unit clock advance gives \(F_6=U+w\mathcal P_1(c), F_7=U+w\mathcal P_2(c)\) by the real one-exit compression, with \(F_5\subset U+\mathbb Rw\) by \(CF_5\subset F_6\). If \(f_4=4\) then \(F_4=U\) invariant would force \(f_5\ge6\), impossible. Thus \(f_4=3\). If \(f_5=5\), then \(F_5=U+\mathbb Rw\), and \(w\) can be cleared on the four literal mask axes in true grade five. This is exactly the [refunded fifth-debut obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md): the genuine grade-six affine and grade-seven quadratic head with full grade-five masks permits at most four distinct nonzero unmasked clocks, contrary to the actual scalar moments. Therefore \(f_5=4\), and its visible map has rank exactly one (otherwise the full four-axis \(F_5\) would again be impossible). Its silent three-dimensional kernel is \(F_4\).

## 3. Finite restraint on the latest clean clock

The surviving two clean labels belong to a finite nonzero \(\kappa\) pencil \(S=K+\kappa L\). If \(u\) is the later actual clean clock and \(a\) the earlier, set \(B_u(x)=(K(x)L(u)-K(u)L(x))/(x-u)\). Lower triangularity at that single earlier row now gives \(JB_u(a)=0\), with \(a\) also a root of \(B_u\). All candidate clocks are real and \(K(u)L(u)\ne0\). The actual polynomial
\[
                       \operatorname{Res}_x(B_u,JB_u)
                               =27247602644230864896\,K(u)L_7'(u)^2 Z_{60}(u)
\]
has the exact residual \(Z_{60}\) recorded in the packet. This is verified by 79 exact rational replays: the unnormalized Sylvester determinant has degree at most 78 in \(u\) because its thirteen rows have coefficient degree at most six. The displayed product has the same degree bound and therefore the evaluations prove the identity. The residual \(Z_{60}\) has exactly six distinct real roots, isolated by exact rational intervals.

Thus either the last clean lies at one of these six values, or \(L_7'(u)=0\). In the latter case \(K(u)+7L_7(u)=uL_7'(u)=0\), meaning the fixed Lobatto pencil \(\kappa=7\); the earlier clean must then be its origin, because every two distinct proper Lobatto pairs have nonzero primitive by the fixed split-prime certificate. The remaining physical dirty clocks need not be those of the reference pencil. This is a finite restriction only; neither those algebraic cases nor the fixed case is claimed impossible here.

## Replay

Fast uses exact FLINT polynomial resultants; direct uses signed rational Sylvester determinants and independent polynomial division. Both verify the fixed right-kernel split product and exact real-root isolation. This is an exact arithmetic and written analysis packet, not a native Lean proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
